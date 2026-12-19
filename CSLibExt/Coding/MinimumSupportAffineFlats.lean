/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.BinaryReedMullerParameters
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic

/-!
# Minimum supports of binary Reed–Muller evaluation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.16 and Proposition 5.17, pp. 140–141.
Vadhan describes full-grid Reed–Muller evaluation and gives a relative distance bound from the
degree and field size. The binary minimum-support geometry and equality cases are proved here, not
claimed in that proposition. -/

@[expose] public section

namespace Cslib.CodingTheory.ReedMuller.MinimumFlats

open Finset Module MvPolynomial
local notation "B" => ZMod 2
local notation:max "V" m:max => (Fin m → ZMod 2)
variable {m r : ℕ}

private lemma bit (b : B) : b = 0 ∨ b = 1 := (by decide : ∀ z : B, z = 0 ∨ z = 1) b
private lemma powbit (b : B) {j : ℕ} (hj : j ≠ 0) : b ^ j = b := by
  rcases bit b with rfl | rfl <;> simp [hj]

private lemma monval (s : Fin m →₀ ℕ) (b : B) (x : V m) :
    eval x (monomial s b) = b * ∏ i ∈ s.support, x i := by
  rw [eval_monomial, Finsupp.prod]; congr 1
  exact prod_congr rfl fun i hi ↦ powbit _ (Finsupp.mem_support_iff.mp hi)

private lemma term_diff (S : Finset (Fin m)) (h : S.card ≤ r + 1) (v : V m) (b : B) :
    (fun x : V m ↦ b * (∏ i ∈ S, x i) + b * (∏ i ∈ S, (x + v) i)) ∈ code B (Fin m) r := by
  let E := S.powerset.erase S
  let p (T : Finset (Fin m)) : MvPolynomial (Fin m) B := C (b * ∏ i ∈ S \ T, v i) * ∏ i ∈ T, X i
  apply mem_code_iff.mpr; refine ⟨∑ T ∈ E, p T, totalDegree_finsetSum_le ?_, ?_⟩
  · intro T ht; obtain ⟨ne, sub⟩ := mem_erase.mp ht
    have lt := card_lt_card (ssubset_of_subset_of_ne (mem_powerset.mp sub) ne)
    apply (totalDegree_mul ..).trans; rw [totalDegree_C, zero_add]
    exact (totalDegree_finsetProd ..).trans (by simpa using (show T.card ≤ r by omega))
  · intro x; let t (T : Finset (Fin m)) := (∏ i ∈ T, x i) * ∏ i ∈ S \ T, v i
    have eq := sum_erase_add S.powerset t (mem_powerset.mpr Subset.rfl : S ∈ S.powerset)
    change (∑ T ∈ E, t T) + t S = _ at eq
    rw [map_sum]; simp only [p, map_mul, eval_C, map_prod, eval_X, Pi.add_apply, prod_add]
    change (∑ T ∈ E, (b * ∏ i ∈ S \ T, v i) * ∏ i ∈ T, x i) =
      b * (∏ i ∈ S, x i) + b * ∑ T ∈ S.powerset, t T
    rw [← eq, mul_add, show t S = ∏ i ∈ S, x i by simp [t], add_left_comm,
      CharTwo.add_self_eq_zero, add_zero, mul_sum]
    exact sum_congr rfl fun T _ ↦ by dsimp [t]; ring

/-- **A binary translation difference lowers positive degree.**
If $w$ is a binary evaluation word on $m$ variables of order at most $r+1$, its sum with
any translate has order at most $r$. The polynomial representative need not be multilinear:
on binary inputs every positive exponent reduces to one. In the expansion of a translated
squarefree monomial, the full-support term cancels, leaving only proper subsets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.16, p. 140;
the construction supplies evaluation-code context. The degree drop for binary differences is
proved here. -/
theorem difference (w : V m → B) (hw : w ∈ code B (Fin m) (r + 1)) (v : V m) :
    (fun x ↦ w x + w (x + v)) ∈ code B (Fin m) r := by
  obtain ⟨p, hp, h⟩ := mem_code_iff.mp hw
  let f (s : Fin m →₀ ℕ) (x : V m) := eval x (monomial s (p.coeff s))
  have expand (x : V m) : w x = ∑ s ∈ p.support, f s x := by
    rw [← h]; conv_lhs => rw [p.as_sum, map_sum]
  have eq : (fun x ↦ w x + w (x + v)) = ∑ s ∈ p.support, fun x ↦ f s x + f s (x + v) := by
    funext x; simp only [Finset.sum_apply, expand, sum_add_distrib]
  rw [eq]; apply Submodule.sum_mem; intro s hs
  simp only [f, monval]; apply term_diff
  calc _ = ∑ _i ∈ s.support, 1 := by simp
       _ ≤ s.sum (fun _ e ↦ e) := sum_le_sum fun i hi ↦
         Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
       _ ≤ r + 1 := (le_totalDegree hs).trans hp

/-- **Support of a binary word.**
For arbitrary binary values at all sites of the $m$-cube, collect the sites with value
one, equivalently the nonzero values. This finite set has cardinality equal to Hamming weight.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.16 and Proposition 5.17(2), pp. 140–141;
the evaluation model is used here, while this file works with absolute binary support. -/
def supp (w : V m → B) := univ.filter (fun x ↦ w x ≠ 0)
/-- **The difference support is exactly the symmetric difference.**
For any binary word on the $m$-cube and any displacement, the translation difference is
nonzero precisely where the two supports disagree. No code or degree bound is necessary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.16, p. 140; this support identity is binary arithmetic used in the local classification. -/
theorem difference_support (w : V m → B) (v : V m) :
    supp (fun x ↦ w x + w (x + v)) = symmDiff (supp w) (supp fun x ↦ w (x + v)) := by
  ext x; simp only [Finset.symmDiff_def, mem_union, mem_sdiff, supp, mem_filter, mem_univ, true_and]
  exact (by decide : ∀ a b : B, a + b ≠ 0 ↔ (a ≠ 0 ∧ ¬b ≠ 0) ∨ (b ≠ 0 ∧ ¬a ≠ 0)) _ _

private lemma translated_card (w : V m → B) (v : V m) :
    (supp fun x ↦ w (x + v)).card = (supp w).card := by
  classical
  let e := Equiv.addRight v
  unfold supp; rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv (fun _ ↦ Iff.rfl))

/-- **Every translate of a minimum support agrees with it or is disjoint.**
Assume $0\le r\le m$, binary order at most $r$, and weight exactly $2^{m-r}$. For any
direction $v$, either translating by $v$ fixes the whole word or the two supports have
empty intersection. The proof compares the weight of its difference with twice its own
weight. The order-zero case is the full support and needs no negative-order code.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Proposition 5.17(2), pp. 140–141;
the book gives a relative distance estimate. The exact binary distance used here is the merged
theorem, and the translate dichotomy is a local deduction. -/
theorem translates (hr : r ≤ m) (w : V m → B) (hw : w ∈ code B (Fin m) r)
    (wt : hammingNorm w = 2 ^ (m - r)) (v : V m) :
    (∀ x, w (x + v) = w x) ∨ Disjoint (supp w) (supp fun x ↦ w (x + v)) := by
  let S := supp w; let T := supp (fun x ↦ w (x + v)); change S.card = _ at wt
  have same : T.card = S.card := translated_card w v
  cases r with
  | zero =>
    have full : S = univ := eq_univ_of_card _ (by simpa [Fintype.card_fun, ZMod.card] using wt)
    left; intro x; have non (y) : w y ≠ 0 := (mem_filter.mp (full ▸ mem_univ y : y ∈ S)).2
    exact ((bit _).resolve_left (non (x + v))).trans ((bit _).resolve_left (non x)).symm
  | succ r =>
    let D (x : V m) := w x + w (x + v)
    by_cases z : D = 0
    · left; intro x; have e := congrFun z x; change w x + w (x + v) = 0 at e
      exact (eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
    · right; have md := (binary_parameters m r (by omega)).2.2.2
      rw [LinearCode.minDist_eq_minWeight] at md
      have lo := LinearCode.minWeight_le (difference w hw v) z
      rw [md] at lo; have lower : 2 ^ (m - r) ≤ (supp D).card := by exact_mod_cast lo
      have sub : supp D ⊆ S ∪ T := by
        intro x hx; simp only [S, T, supp, mem_filter, mem_univ, true_and, mem_union, D] at hx ⊢
        by_contra! h; simp [h.1, h.2] at hx
      have hi := card_le_card sub; have count := card_union_add_card_inter S T
      rw [show m - r = m - (r + 1) + 1 by omega, pow_succ] at lower
      apply disjoint_iff_inter_eq_empty.mpr; apply card_eq_zero.mp; change (S ∩ T).card = 0; omega

/-- **Period subspace of a binary word.**
For a word on the binary $m$-cube, take the displacements under which every value is
unchanged. Periods form a binary linear subspace irrespective of membership in a code:
addition composes translations and there are just two possible scalars.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.16, p. 140; this period space is introduced here to classify minimal binary supports. -/
def periods (w : V m → B) : Submodule B (V m) where
  carrier := {v | ∀ x, w (x + v) = w x}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb x ↦ by rw [← add_assoc, hb, ha]
  smul_mem' := fun c v h ↦ by rcases bit c with rfl | rfl <;> simp_all

/-- **Indicator of an affine coset.**
Given a binary subspace $D\le\mathbb F_2^m$ and a base point $a$, the word is one exactly
when $x-a$ lies in $D$. The description is independent of the choice of a point within
the same coset; it represents a nonempty flat even when its dimension is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.16, p. 140;
these binary affine indicators are the candidates in the local characterization, not a family
identified by the source. -/
noncomputable def indicator (a : V m) (D : Submodule B (V m)) (x : V m) : B := by
  classical exact if x - a ∈ D then 1 else 0

/-- **Cardinality and intrinsic direction of a coset indicator.**
For every binary subspace $D$ and base point $a$ in the $m$-cube, its indicator has weight
$2^{\dim D}$ and period space exactly $D$. Thus the directions can be recovered from the
word itself even though the choice of $a$ is not unique.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.16, p. 140; this geometry of binary coset indicators is established here. -/
theorem shape (a : V m) (D : Submodule B (V m)) :
    hammingNorm (indicator a D) = 2 ^ finrank B D ∧ periods (indicator a D) = D := by
  classical
  have mem (x : V m) : indicator a D x ≠ 0 ↔ x - a ∈ D := by simp [indicator]
  constructor
  · unfold hammingNorm; rw [← Fintype.card_subtype]; let e := Equiv.subRight a
    have eq := Fintype.card_congr (e.subtypeEquiv
      (p := fun x ↦ indicator a D x ≠ 0) (q := fun x ↦ x ∈ D) mem)
    exact eq.trans (by change Fintype.card D = _
                       rw [Module.card_eq_pow_finrank (K := B), ZMod.card])
  · ext v; constructor
    · intro hv; have h := hv a; change indicator a D (a + v) = indicator a D a at h
      have := (mem (a + v)).mp (by rw [h]; simp [indicator]); simpa using this
    · intro hv x; have iff : (x + v) - a ∈ D ↔ x - a ∈ D := by
        rw [show x + v - a = (x - a) + v by abel]; exact D.add_mem_iff_left hv
      simp only [indicator, iff]

private noncomputable def linearPoly (L : (V m) →ₗ[B] B) : MvPolynomial (Fin m) B :=
  ∑ j, C (L (Pi.basisFun B (Fin m) j)) * X j
private lemma eval_linear (L : (V m) →ₗ[B] B) (x : V m) : eval x (linearPoly L) = L x := by
  have h := congrArg L ((Pi.basisFun B (Fin m)).sum_repr x)
  simpa [linearPoly, map_sum, Pi.basisFun_repr, smul_eq_mul, mul_comm] using h

/-- **An affine indicator is a product of affine binary equations.**
For a subspace $D$ in dimension $m$ and a base point $a$, use the coordinates of the
quotient by $D$: its dimension is the codimension of the flat. There is one polynomial
factor of degree at most one per quotient coordinate. Their product evaluates to the
coset indicator, so this word belongs to the Reed–Muller code of order $\operatorname{codim}D$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.16, p. 140;
membership via this explicit product for an arbitrary binary affine flat is proved here. -/
theorem equations (a : V m) (D : Submodule B (V m)) : let q := finrank B ((V m) ⧸ D)
    ∃ f : Fin q → MvPolynomial (Fin m) B, (∀ j, (f j).totalDegree ≤ 1) ∧
    (∀ x, eval x (∏ j, f j) = indicator a D x) ∧ indicator a D ∈ code B (Fin m) q := by
  classical
  intro q; let e := (finBasis B ((V m) ⧸ D)).equivFun
  let L (j : Fin q) : (V m) →ₗ[B] B := (LinearMap.proj j) ∘ₗ e.toLinearMap ∘ₗ D.mkQ
  let f j := C (1 + L j a) + linearPoly (L j)
  have deg j : (f j).totalDegree ≤ 1 := by
    apply (totalDegree_add ..).trans
      (max_le (by rw [totalDegree_C]; decide) (totalDegree_finsetSum_le ?_))
    intro i _; exact (totalDegree_mul ..).trans (by simp)
  have ev (j : Fin q) (x : V m) : eval x (f j) = 1 - (L j (x - a)) := by
    simp [f, eval_linear, CharTwo.neg_eq, sub_eq_add_neg, add_comm, add_assoc]
  have ker (x : V m) : (∀ j, L j x = 0) ↔ x ∈ D := by
    rw [← Submodule.Quotient.mk_eq_zero]; change _ ↔ D.mkQ x = 0
    rw [← e.injective.eq_iff, map_zero, funext_iff]; rfl
  have value x : eval x (∏ j, f j) = indicator a D x := by
    rw [map_prod]; simp_rw [ev]; unfold indicator; split_ifs with h
    · simp [(ker _).mpr h]
    · obtain ⟨j, hj⟩ := not_forall.mp (fun all ↦ h ((ker _).mp all))
      exact prod_eq_zero (mem_univ j) (by rw [(bit _).resolve_left hj, sub_self])
  exact ⟨f, deg, value, mem_code_iff.mpr ⟨_, (totalDegree_finsetProd ..).trans
    ((sum_le_sum (fun j _ ↦ deg j)).trans_eq (by simp)), value⟩⟩

/-- **Classification of all minimum-weight words.**
For natural $r\le m$, a binary word on $m$ variables is in the order-$r$ Reed–Muller code
and has absolute weight $2^{m-r}$ iff it is the indicator of a coset of a subspace of
dimension $m-r$. The indicator describes the entire word, since the only nonzero binary
value is one. No assumption about the support being aligned with coordinate axes is made.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.16 and Proposition 5.17(2), pp. 140–141;
the source gives the evaluation model and a degree-dependent distance estimate. The exact
classification here is not asserted by that estimate. -/
theorem classify (hr : r ≤ m) (w : V m → B) :
    (w ∈ code B (Fin m) r ∧ hammingNorm w = 2 ^ (m - r)) ↔
    ∃ a : V m, ∃ D : Submodule B (V m), finrank B D = m - r ∧ w = indicator a D := by
  classical
  constructor
  · rintro ⟨hw, wt⟩
    have pos : 0 < (supp w).card := by change 0 < hammingNorm w; rw [wt]; positivity
    obtain ⟨a, ha⟩ := card_pos.mp pos
    have wa : w a = 1 := (bit _).resolve_left (mem_filter.mp ha).2
    let D := periods w
    have eq : w = indicator a D := by
      funext x; unfold indicator; split_ifs with h
      · have hh := h a; change w (a + (x - a)) = w a at hh; simpa [wa] using hh
      · rcases bit (w x) with zero | one
        · exact zero
        · have dis := (translates hr w hw wt (x - a)).resolve_left h
          apply False.elim; apply disjoint_left.mp dis ha; apply mem_filter.mpr
          exact ⟨mem_univ _, by simp [one]⟩
    refine ⟨a, D, ?_, eq⟩; rw [eq, (shape a D).1] at wt
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) wt
  · rintro ⟨a, D, rank, rfl⟩
    have eq : finrank B ((V m) ⧸ D) = r := by
      have h := D.finrank_quotient_add_finrank; rw [finrank_fin_fun, rank] at h; omega
    obtain ⟨_, _, _, mem⟩ := equations a D; exact ⟨eq ▸ mem, by rw [(shape a D).1, rank]⟩

/-- **No overcount from descriptions of the same affine flat.**
In the binary $m$-cube two coset indicators are equal exactly when the direction spaces
agree and their base points differ by a direction. For each fixed direction $D$, the
number of distinct words obtained as the base point varies is $2^{m-\dim D}$, not $2^m$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.16, p. 140;
this equality test and count concern the local coset description of minimum supports. -/
theorem parametrization (a b : V m) (D H : Submodule B (V m)) :
    (indicator a D = indicator b H ↔ D = H ∧ a - b ∈ D) ∧
    (Set.range (fun x ↦ indicator x D)).ncard = 2 ^ (m - finrank B D) := by
  classical
  have iff (x y : V m) : indicator x D = indicator y D ↔ D.mkQ x = D.mkQ y := by
    constructor
    · intro e; have h := congrFun e x; apply (Submodule.Quotient.eq D).mpr
      by_contra out; simp [indicator, out] at h
    · intro e; funext z; have h t : z - t ∈ D ↔ D.mkQ z = D.mkQ t := (Submodule.Quotient.eq D).symm
      simp only [indicator, h, e]
  constructor
  · constructor
    · intro e; have eq := congrArg periods e; rw [(shape a D).2, (shape b H).2] at eq
      subst H; exact ⟨rfl, (Submodule.Quotient.eq D).mp ((iff a b).mp e)⟩
    · rintro ⟨rfl, h⟩; exact (iff ..).mpr ((Submodule.Quotient.eq D).mpr h)
  · let rep := Function.surjInv D.mkQ_surjective
    have sec := Function.rightInverse_surjInv D.mkQ_surjective
    let f (q : (V m) ⧸ D) := indicator (rep q) D
    have eq : Set.range (fun x ↦ indicator x D) = Set.range f := by
      ext w; constructor
      · rintro ⟨x, rfl⟩; exact ⟨D.mkQ x, (iff ..).mpr (sec _)⟩
      · rintro ⟨q, rfl⟩; exact ⟨rep q, rfl⟩
    have inj : Function.Injective f := fun x y h ↦
      (sec x).symm.trans (((iff ..).mp h).trans (sec y))
    rw [eq, Set.ncard_range_of_injective inj, Module.natCard_eq_pow_finrank (K := B),
      Submodule.finrank_quotient, finrank_fin_fun, Nat.card_eq_fintype_card, ZMod.card]

/-- **Constant and singleton endpoints.**
For every binary ambient dimension $m$, order zero has only the all-one word at minimum
weight. At order $m$ the minimum words are exactly the individual point indicators.
When $m=0$ both descriptions give the same unique nonzero word on a one-point cube.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.16 and Proposition 5.17(2), pp. 140–141;
these endpoint statements are consequences of the binary classification here, not of the cited
relative lower bound. -/
theorem endpoints (w : V m → B) :
    ((w ∈ code B (Fin m) 0 ∧ hammingNorm w = 2 ^ m) ↔ w = 1) ∧
    ((w ∈ code B (Fin m) m ∧ hammingNorm w = 1) ↔
      ∃ a : V m, ∀ x, w x = if x = a then 1 else 0) := by
  have h₀ := classify (Nat.zero_le m) w; have hm := classify (le_refl m) w
  simp only [Nat.sub_zero] at h₀; simp only [Nat.sub_self, pow_zero] at hm
  rw [h₀, hm]; constructor
  · constructor
    · rintro ⟨a, D, rank, rfl⟩
      have eq := D.eq_top_of_finrank_eq (rank.trans (finrank_fin_fun B).symm)
      funext x; simp [eq, indicator]
    · rintro rfl; exact ⟨0,⊤, by simp, by funext x; simp [indicator]⟩
  · constructor
    · rintro ⟨a, D, rank, rfl⟩; refine ⟨a, fun x ↦ ?_⟩
      simp [indicator, Submodule.finrank_eq_zero.mp rank, sub_eq_zero]
    · rintro ⟨a, h⟩; exact ⟨a,⊥, by simp, by funext x; simpa [indicator, sub_eq_zero] using h x⟩

/-- **The positive codimension is the exact least code order.**
For $r+1\le m$ and a binary direction space of dimension $m-(r+1)$, the coset indicator
belongs to order $r+1$ but not to order $r$. Although different formal polynomials can
have the same binary evaluations, no representative of order at most $r$ suffices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.16 and Proposition 5.17(2), pp. 140–141;
exact least binary order is deduced here using the merged exact distance, not the source's
degree-based lower estimate. -/
theorem least_order (hr : r + 1 ≤ m) (a : V m) (D : Submodule B (V m))
    (rank : finrank B D = m - (r + 1)) :
    indicator a D ∈ code B (Fin m) (r + 1) ∧ indicator a D ∉ code B (Fin m) r := by
  obtain ⟨mem, wt⟩ := (classify hr (indicator a D)).mpr ⟨a, D, rank, rfl⟩
  refine ⟨mem, fun lower ↦ ?_⟩
  have ne := hammingNorm_pos_iff.mp (show 0 < hammingNorm (indicator a D) by rw [wt]; positivity)
  have le := LinearCode.minWeight_le lower ne
  rw [← LinearCode.minDist_eq_minWeight, (binary_parameters m r (by omega)).2.2.2, wt] at le
  have bad : 2 ^ (m - r) ≤ 2 ^ (m - (r + 1)) := by exact_mod_cast le
  rw [show m - r = m - (r + 1) + 1 by omega, pow_succ] at bad
  have hp : 0 < 2 ^ (m - (r + 1)) := by positivity
  omega

end Cslib.CodingTheory.ReedMuller.MinimumFlats
