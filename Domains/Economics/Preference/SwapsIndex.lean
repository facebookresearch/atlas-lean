/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import MathlibExt.Order.StrictTotalOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Sets
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith

/-!
# The swaps index recovers a monotone preference

Choice data on a finite set `X` of alternatives are a collection of observations
(`Collection`): for each menu `A` and alternative `a ∈ A`, the relative frequency `f.freq A a` of
facing `A` and choosing `a`. A preference is a strict linear order on `X`, main's
`MathlibExt.Order.StrictTotalOrder`, with `P.lt x y` read as `x` preferred to `y`. Each
preference `P` is charged the weighted number of swaps `f.swaps P`: for every observation, the
alternatives of the menu that `P` ranks above the chosen one, weighted by the frequency of the
observation. The swaps index of `f` is the least weighted number of swaps
(`Collection.swapsIndex`), and the swaps preferences of `f` are the preferences that attain it
(`Collection.IsSwapsPreference`, `Collection.isSwapsPreference_iff_swaps_eq_swapsIndex`). If `f`
is `P`-monotone (`Collection.IsPMonotone`), then `P` is a swaps preference of `f`, and the only one
if every menu has positive frequency (`Collection.isSwapsPreference_of_isPMonotone`).

The weighted number of swaps of a preference is a sum over ordered pairs `(x, a)`, with `x` ranked
above `a`, of the frequency `g x a` with which `a` is chosen from a menu that contains `x`. Each
unordered pair contributes `g x a` or `g a x`, according to the order of `x` and `a`, and
`P`-monotonicity says that `P` orders each pair so that its contribution is the smaller one,
strictly when the menu of the pair has positive frequency.

## References

* J. Apesteguia and M. A. Ballester, *A measure of rationality and welfare*, Journal of Political
  Economy 123(6) (2015), 1278–1310: Section II (pp. 1281–1282), Section IV (p. 1288) and
  Theorem 1 (p. 1291).
-/

@[expose] public section

namespace MathlibExt.Economics.Preference.SwapsIndex

open MathlibExt.Order

/-- **Collection of observations.** For a finite set $X$ of alternatives, a collection of
observations $f$ assigns to each observation $(A, a)$, a menu $A \subseteq X$ together with an
alternative $a \in A$, a number $f(A, a) \ge 0$, the relative frequency of facing $A$ and choosing
$a$, such that $\sum_{(A, a)} f(A, a) = 1$. The values $f(A, a)$ with $a \notin A$ are not used.

Source: introduced here, for the collections of observations of J. Apesteguia and
M. A. Ballester, *A measure of rationality and welfare*, Journal of Political Economy 123(6)
(2015), 1278–1310, Section II (p. 1281), which are stated there with positive values.
-/
structure Collection (X : Type*) [Fintype X] where
  /-- The relative frequency of facing the menu `A` and choosing `a`. -/
  freq : Finset X → X → ℝ
  /-- Frequencies are nonnegative. -/
  freq_nonneg : ∀ A, ∀ a ∈ A, 0 ≤ freq A a
  /-- The frequencies of the observations add up to one. -/
  sum_freq : ∑ A : Finset X, ∑ a ∈ A, freq A a = 1

-- A finite type has a strict total order: the order of an enumeration of its elements.
private theorem nonempty_strictTotalOrder (X : Type*) [Finite X] :
    Nonempty (StrictTotalOrder X) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  exact ⟨{ lt := fun x y => e x < e y
           irrefl := fun x => lt_irrefl (e x)
           trans := fun h1 h2 => lt_trans h1 h2
           total := fun h => lt_or_gt_of_ne (e.injective.ne h) }⟩

-- A finite type has finitely many strict total orders.
private theorem finite_strictTotalOrder (X : Type*) [Finite X] : Finite (StrictTotalOrder X) :=
  Finite.of_injective StrictTotalOrder.lt fun _ _ h => StrictTotalOrder.ext h

namespace Collection

variable {X : Type*} [Fintype X]

open Classical in
/-- **Weighted number of swaps.** For a collection of observations $f$ on a finite set $X$ and a
preference $P$, a strict linear order on $X$ in which $x \mathrel{P} y$ means that $x$ is preferred
to $y$, the weighted number of swaps of $P$ is
$\sum_{(A, a)} f(A, a) \, |\{x \in A : x \mathrel{P} a\}|$.

Source: introduced here, for the measure of the inconsistency of a collection with respect to a
preference of J. Apesteguia and M. A. Ballester, *A measure of rationality and welfare*, Journal of
Political Economy 123(6) (2015), 1278–1310, Section II (p. 1282).
-/
noncomputable def swaps (f : Collection X) (P : StrictTotalOrder X) : ℝ :=
  ∑ A : Finset X, ∑ a ∈ A, f.freq A a * ((A.filter fun x => P.lt x a).card : ℝ)

/-- **Swaps preference.** A preference $P$, a strict linear order on the finite set $X$, is a swaps
preference of a collection of observations $f$ if its weighted number of swaps
$\sum_{(A, a)} f(A, a) \, |\{x \in A : x \mathrel{P} a\}|$ is the least among all strict linear
orders on $X$.

Source: introduced here, for the swaps preferences of J. Apesteguia and M. A. Ballester, *A
measure of rationality and welfare*, Journal of Political Economy 123(6) (2015), 1278–1310,
Section II (p. 1282).
-/
def IsSwapsPreference (f : Collection X) (P : StrictTotalOrder X) : Prop :=
  ∀ Q : StrictTotalOrder X, f.swaps P ≤ f.swaps Q

/-- **Swaps index.** For a collection of observations $f$ on a finite set $X$, the swaps index
$I_S(f)$ is the least weighted number of swaps
$\sum_{(A, a)} f(A, a) \, |\{x \in A : x \mathrel{P} a\}|$ among all preferences $P$, the strict
linear orders on $X$.

Source: introduced here, for the swaps index of J. Apesteguia and M. A. Ballester, *A measure of
rationality and welfare*, Journal of Political Economy 123(6) (2015), 1278–1310, Section II
(p. 1282).
-/
noncomputable def swapsIndex (f : Collection X) : ℝ :=
  ⨅ P : StrictTotalOrder X, f.swaps P

-- Every collection has a swaps preference.
theorem exists_isSwapsPreference (f : Collection X) : ∃ P, f.IsSwapsPreference P := by
  have := nonempty_strictTotalOrder X
  have := finite_strictTotalOrder X
  exact Finite.exists_min f.swaps

-- The swaps preferences are the preferences whose weighted number of swaps is the swaps index.
theorem isSwapsPreference_iff_swaps_eq_swapsIndex (f : Collection X) (P : StrictTotalOrder X) :
    f.IsSwapsPreference P ↔ f.swaps P = f.swapsIndex := by
  obtain ⟨P₀, hP₀⟩ := exists_isSwapsPreference f
  have hbdd : BddBelow (Set.range f.swaps) := ⟨f.swaps P₀, by rintro _ ⟨Q, rfl⟩; exact hP₀ Q⟩
  have := nonempty_strictTotalOrder X
  have hidx : f.swapsIndex = f.swaps P₀ := le_antisymm (ciInf_le hbdd P₀) (le_ciInf hP₀)
  rw [hidx]
  exact ⟨fun h => le_antisymm (h P₀) (hP₀ P), fun h Q => h ▸ hP₀ Q⟩

/-- **Monotone collection.** For a preference $P$ on the finite set $X$, a collection of
observations $f$ is $P$-monotone if $x \mathrel{P} y$ implies
$\sum_{A \supseteq \{x, y\}} f(A, x) \ge \sum_{A \supseteq \{x, y\}} f(A, y)$, with strict
inequality whenever $\sum_{a \in \{x, y\}} f(\{x, y\}, a) > 0$.

Source: introduced here, for the $P$-monotonicity of J. Apesteguia and M. A. Ballester, *A measure
of rationality and welfare*, Journal of Political Economy 123(6) (2015), 1278–1310, Section IV
(p. 1288).
-/
def IsPMonotone [DecidableEq X] (f : Collection X) (P : StrictTotalOrder X) : Prop :=
  ∀ x y, P.lt x y →
    (∑ A ∈ Finset.univ.filter (fun A => {x, y} ⊆ A), f.freq A y ≤
        ∑ A ∈ Finset.univ.filter (fun A => {x, y} ⊆ A), f.freq A x) ∧
      (0 < ∑ a ∈ ({x, y} : Finset X), f.freq {x, y} a →
        ∑ A ∈ Finset.univ.filter (fun A => {x, y} ⊆ A), f.freq A y <
          ∑ A ∈ Finset.univ.filter (fun A => {x, y} ⊆ A), f.freq A x)

section Proof

variable [DecidableEq X]

-- The frequency with which `a` is chosen from a menu that contains `x`.
private noncomputable def pairFreq (f : Collection X) (x a : X) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A => {x, a} ⊆ A), f.freq A a

open Classical in
-- The weighted number of swaps of `Q` is the sum, over the ordered pairs `(x, a)` with `x` ranked
-- above `a`, of the frequency with which `a` is chosen from a menu that contains `x`.
private theorem swaps_eq_sum_pairFreq (f : Collection X) (Q : StrictTotalOrder X) :
    f.swaps Q = ∑ x, ∑ a, if Q.lt x a then pairFreq f x a else 0 := by
  have hterm : ∀ (A : Finset X) (a : X), a ∈ A →
      f.freq A a * ((A.filter fun x => Q.lt x a).card : ℝ) =
        ∑ x, if a ∈ A ∧ x ∈ A ∧ Q.lt x a then f.freq A a else 0 := by
    intro A a ha
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hset : (Finset.univ.filter fun x => a ∈ A ∧ x ∈ A ∧ Q.lt x a) =
        A.filter fun x => Q.lt x a := by
      ext x
      simp [ha]
    rw [hset]
  have hA : ∀ A : Finset X, (∑ a ∈ A, f.freq A a * ((A.filter fun x => Q.lt x a).card : ℝ)) =
      ∑ a, ∑ x, if a ∈ A ∧ x ∈ A ∧ Q.lt x a then f.freq A a else 0 := by
    intro A
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A), Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    have h0 : ∑ a ∈ Finset.univ.filter (· ∉ A),
        (∑ x, if a ∈ A ∧ x ∈ A ∧ Q.lt x a then f.freq A a else 0) = 0 :=
      Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun x _ => by
        rw [Finset.mem_filter] at ha
        simp [ha.2]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun a ha => hterm A a ha
  have hswap : ∀ G : Finset X → X → X → ℝ,
      (∑ A, ∑ a, ∑ x, G A a x) = ∑ x, ∑ a, ∑ A, G A a x := by
    intro G
    calc (∑ A, ∑ a, ∑ x, G A a x) = ∑ A, ∑ x, ∑ a, G A a x :=
          Finset.sum_congr rfl fun A _ => Finset.sum_comm
      _ = ∑ x, ∑ A, ∑ a, G A a x := Finset.sum_comm
      _ = ∑ x, ∑ a, ∑ A, G A a x := Finset.sum_congr rfl fun x _ => Finset.sum_comm
  unfold swaps pairFreq
  simp_rw [hA]
  rw [hswap]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
  split_ifs with hxa
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    by_cases hx : x ∈ A <;> by_cases ha : a ∈ A <;> simp [hx, ha, hxa]
  · exact Finset.sum_eq_zero fun A _ => by simp [hxa]

-- `P`-monotonicity compares the frequencies of the two orders of a pair.
private theorem pairFreq_le_of_isPMonotone {f : Collection X} {P : StrictTotalOrder X}
    (h : f.IsPMonotone P) {x a : X} (hxa : P.lt x a) : pairFreq f x a ≤ pairFreq f a x := by
  have := (h x a hxa).1
  unfold pairFreq
  rwa [Finset.pair_comm a x]

-- If, moreover, the menu of the pair has positive frequency, the comparison is strict.
private theorem pairFreq_lt_of_isPMonotone {f : Collection X} {P : StrictTotalOrder X}
    (h : f.IsPMonotone P) {x a : X} (hxa : P.lt x a)
    (hpos : 0 < ∑ b ∈ ({x, a} : Finset X), f.freq {x, a} b) :
    pairFreq f x a < pairFreq f a x := by
  have := (h x a hxa).2 hpos
  unfold pairFreq
  rwa [Finset.pair_comm a x]

open Classical in
-- The contribution of the pair `(x, a)` in both orders: a `P`-monotone `P` contributes at most as
-- much as any other preference `Q`.
private theorem pair_le {f : Collection X} {P : StrictTotalOrder X} (h : f.IsPMonotone P)
    (Q : StrictTotalOrder X) (x a : X) :
    ((if P.lt x a then pairFreq f x a else 0) + if P.lt a x then pairFreq f a x else 0) ≤
      (if Q.lt x a then pairFreq f x a else 0) + if Q.lt a x then pairFreq f a x else 0 := by
  by_cases hxa : x = a
  · subst hxa
    simp [P.irrefl, Q.irrefl]
  rcases P.total hxa with hP | hP
  · have hP' : ¬ P.lt a x := fun h' => P.irrefl x (P.trans hP h')
    have hle := pairFreq_le_of_isPMonotone h hP
    rcases Q.total hxa with hQ | hQ
    · have hQ' : ¬ Q.lt a x := fun h' => Q.irrefl x (Q.trans hQ h')
      simp [hP, hP', hQ, hQ']
    · have hQ' : ¬ Q.lt x a := fun h' => Q.irrefl x (Q.trans h' hQ)
      simp [hP, hP', hQ, hQ', hle]
  · have hP' : ¬ P.lt x a := fun h' => P.irrefl x (P.trans h' hP)
    have hle := pairFreq_le_of_isPMonotone h hP
    rcases Q.total hxa with hQ | hQ
    · have hQ' : ¬ Q.lt a x := fun h' => Q.irrefl x (Q.trans hQ h')
      simp [hP, hP', hQ, hQ', hle]
    · have hQ' : ¬ Q.lt x a := fun h' => Q.irrefl x (Q.trans h' hQ)
      simp [hP, hP', hQ, hQ']

open Classical in
-- Twice the weighted number of swaps of `Q` is the sum of the contributions of the pairs in both
-- orders.
private theorem two_mul_swaps (f : Collection X) (Q : StrictTotalOrder X) :
    2 * f.swaps Q = ∑ x, ∑ a,
      ((if Q.lt x a then pairFreq f x a else 0) + if Q.lt a x then pairFreq f a x else 0) := by
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x a => if Q.lt a x then pairFreq f a x else 0),
    ← swaps_eq_sum_pairFreq]
  exact two_mul _

omit [Fintype X] [DecidableEq X] in
-- Two preferences with no pair ranked in opposite orders are equal.
private theorem eq_of_forall_not_discordant {P Q : StrictTotalOrder X}
    (h : ∀ x a, P.lt x a → ¬ Q.lt a x) : Q = P := by
  refine StrictTotalOrder.ext (funext fun x => funext fun a => propext ⟨fun hQ => ?_, fun hP => ?_⟩)
  · have hxa : x ≠ a := fun e => Q.irrefl x (e ▸ hQ)
    exact (P.total hxa).resolve_right fun hP => h a x hP hQ
  · have hxa : x ≠ a := fun e => P.irrefl x (e ▸ hP)
    exact (Q.total hxa).resolve_right (h x a hP)

end Proof

/-- **The swaps index recovers a monotone preference.** Let $f$ be a collection of observations on
a finite set $X$, and let $P$ be a preference on $X$ such that $f$ is $P$-monotone.
1. $P$ is a swaps preference of $f$.
2. If $\sum_{a \in A} f(A, a) > 0$ for every nonempty menu $A \subseteq X$, then every swaps
   preference of $f$ is $P$.

Source: derived here, for Theorem 1 of J. Apesteguia and M. A. Ballester, *A measure of
rationality and welfare*, Journal of Political Economy 123(6) (2015), 1278–1310 (p. 1291), which
is stated there for collections with positive values.
-/
theorem isSwapsPreference_of_isPMonotone [DecidableEq X] {f : Collection X}
    {P : StrictTotalOrder X} (h : f.IsPMonotone P) :
    f.IsSwapsPreference P ∧
      ((∀ A : Finset X, A.Nonempty → 0 < ∑ a ∈ A, f.freq A a) →
        ∀ Q, f.IsSwapsPreference Q → Q = P) := by
  classical
  have hle : ∀ Q, f.swaps P ≤ f.swaps Q := fun Q => by
    have h2 : 2 * f.swaps P ≤ 2 * f.swaps Q := by
      rw [two_mul_swaps, two_mul_swaps]
      exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ => pair_le h Q x a
    linarith
  refine ⟨hle, fun hpos Q hQ => ?_⟩
  by_contra hne
  have hdisc : ∃ x a, P.lt x a ∧ Q.lt a x := by
    by_contra hnone
    exact hne (eq_of_forall_not_discordant fun x a hP hQ => hnone ⟨x, a, hP, hQ⟩)
  obtain ⟨x, a, hP, hQa⟩ := hdisc
  have hxa : x ≠ a := fun e => P.irrefl x (e ▸ hP)
  have hP' : ¬ P.lt a x := fun h' => P.irrefl x (P.trans hP h')
  have hQ' : ¬ Q.lt x a := fun h' => Q.irrefl x (Q.trans h' hQa)
  have hlt := pairFreq_lt_of_isPMonotone h hP (hpos {x, a} (Finset.insert_nonempty x {a}))
  have h2 : 2 * f.swaps P < 2 * f.swaps Q := by
    rw [two_mul_swaps, two_mul_swaps]
    refine Finset.sum_lt_sum (fun y _ => Finset.sum_le_sum fun b _ => pair_le h Q y b)
      ⟨x, Finset.mem_univ x, Finset.sum_lt_sum (fun b _ => pair_le h Q x b)
        ⟨a, Finset.mem_univ a, ?_⟩⟩
    simp [hP, hP', hQa, hQ', hlt]
  linarith [hQ P]

end Collection

end MathlibExt.Economics.Preference.SwapsIndex
