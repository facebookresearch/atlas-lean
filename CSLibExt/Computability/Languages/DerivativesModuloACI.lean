/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finitely many derivatives modulo ACI
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Lattice.Union

/-!
# A regular expression has finitely many derivatives modulo ACI

ACI equivalence `RegularExpression.ACIEquiv` of Mathlib's regular expressions is the least
congruence that makes the sum associative, commutative and idempotent, defined inductively as
T. Nipkow and D. Traytel define it (Section 4.1 of the paper cited below). Over an alphabet `α`
with decidable equality, the derivative of `r` by a word `w` is `w.foldl RegularExpression.deriv r`:
it is `r` for the empty word, and `(w.foldl deriv r).deriv a` for the word `w ++ [a]`.
Brzozowski's theorem says that the ACI classes of the derivatives of `r` by all words over `α`
are finitely many; this holds over every alphabet with decidable equality, finite or not.

## Main definitions

* `RegularExpression.ACIEquiv`: ACI equivalence, an inductive relation with the three equations
  `r + (s + t) ∼ (r + s) + t`, `r + s ∼ s + r` and `r + r ∼ r`, and the rules for reflexivity,
  symmetry, transitivity, sum, concatenation and star.

## Main results

* `RegularExpression.finite_derivatives_modulo_aci`: for a regular expression `r` over an
  alphabet with decidable equality,
  - the ACI classes `Quot.mk ACIEquiv (w.foldl deriv r)` of the derivatives of `r` by words `w`
    are finitely many;
  - ACI-equivalent expressions have the same language, and ACI equivalence is preserved by the
    derivative by every letter;
  - these classes are the states of a deterministic automaton, with start state the class of
    `r`, a step from the class of `s` to that of `s.deriv a` on each letter `a`, and accepting
    states the classes of the `s` with `s.matchEpsilon`, which accepts `r.matches'`;
  - for every letter `a`, the derivatives of `a*` by the words `aⁿ` are pairwise distinct;
  - two expressions `r` and `s` have the same language exactly when their derivatives agree on
    `matchEpsilon` along every word shorter than the product of the numbers of classes of the
    derivatives of `r` and of `s`.

Along the way: `RegularExpression.ACIEquiv.matches'_eq`, `RegularExpression.ACIEquiv.deriv`,
`RegularExpression.finite_range_quot_mk_foldl_deriv` (the finiteness) and
`RegularExpression.injective_foldl_deriv_replicate_star_char` (the example of `a*`), over an
alphabet with decidable equality for the last three.

## Implementation notes

ACI classes form a join-semilattice under the sum. The finiteness is proved by structural
induction on `r`, with a finite set of classes that contains the class of `r` and is closed under
the derivatives by letters: the class of a derivative of `p * q` is the join of the class of
`s * q`, for a derivative `s` of `p`, and of a finite set of classes of derivatives of `q`; that of
a derivative of `p*` by a nonempty word is the join of the classes of the `s * p*`, for a finite set
of derivatives `s` of `p`.

## References

* T. Nipkow and D. Traytel, *Unified decision procedures for regular expression equivalence*,
  Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558, Springer,
  2014, Sections 3 and 4.1.
* J. A. Brzozowski, *Derivatives of regular expressions*, Journal of the ACM 11 (1964).
-/

@[expose] public section

namespace RegularExpression

variable {α : Type*}

/-- **ACI equivalence of regular expressions.** For regular expressions over an alphabet
$\alpha$, ACI equivalence $\sim$ is the least binary relation such that
$r + (s + t) \sim (r + s) + t$, $r + s \sim s + r$ and $r + r \sim r$ for all regular expressions
$r, s, t$, which is reflexive, symmetric and transitive, and which is closed under sum,
concatenation and star: $r_1 \sim s_1$ and $r_2 \sim s_2$ give $r_1 + r_2 \sim s_1 + s_2$ and
$r_1 \cdot r_2 \sim s_1 \cdot s_2$, and $r \sim s$ gives $r^* \sim s^*$. It is the least
congruence on regular expressions that makes $+$ associative, commutative and idempotent.

Source: T. Nipkow and D. Traytel, "Unified decision procedures for regular expression
equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558,
Springer, 2014, Section 4.1 (the inductive definition of ACI equivalence). -/
inductive ACIEquiv : RegularExpression α → RegularExpression α → Prop
  | add_assoc (r s t : RegularExpression α) : ACIEquiv (r + (s + t)) (r + s + t)
  | add_comm (r s : RegularExpression α) : ACIEquiv (r + s) (s + r)
  | add_idem (r : RegularExpression α) : ACIEquiv (r + r) r
  | refl (r : RegularExpression α) : ACIEquiv r r
  | symm {r s : RegularExpression α} : ACIEquiv r s → ACIEquiv s r
  | trans {r s t : RegularExpression α} : ACIEquiv r s → ACIEquiv s t → ACIEquiv r t
  | add {r₁ r₂ s₁ s₂ : RegularExpression α} :
      ACIEquiv r₁ s₁ → ACIEquiv r₂ s₂ → ACIEquiv (r₁ + r₂) (s₁ + s₂)
  | mul {r₁ r₂ s₁ s₂ : RegularExpression α} :
      ACIEquiv r₁ s₁ → ACIEquiv r₂ s₂ → ACIEquiv (r₁ * r₂) (s₁ * s₂)
  | star {r s : RegularExpression α} : ACIEquiv r s → ACIEquiv r.star s.star

-- Mathlib states no equation for the derivative of a concatenation.
private theorem deriv_mul_eq [DecidableEq α] (r s : RegularExpression α) (a : α) :
    (r * s).deriv a = if r.matchEpsilon then r.deriv a * s + s.deriv a else r.deriv a * s :=
  rfl

namespace ACIEquiv

theorem equivalence : Equivalence (@ACIEquiv α) :=
  ⟨refl, symm, trans⟩

theorem matchEpsilon_eq {r s : RegularExpression α} (h : ACIEquiv r s) :
    r.matchEpsilon = s.matchEpsilon := by
  induction h with
  | add_assoc r s t => simp [matchEpsilon, Bool.or_assoc]
  | add_comm r s => simp [matchEpsilon, Bool.or_comm]
  | add_idem r => simp [matchEpsilon]
  | refl r => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add _ _ ih₁ ih₂ => simp [matchEpsilon, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [matchEpsilon, ih₁, ih₂]
  | star _ _ => rfl

theorem matches'_eq {r s : RegularExpression α} (h : ACIEquiv r s) :
    r.matches' = s.matches' := by
  induction h with
  | add_assoc r s t => simp only [matches'_add, _root_.add_assoc]
  | add_comm r s => simp only [matches'_add, _root_.add_comm]
  | add_idem r => simp only [matches'_add, Language.add_self]
  | refl r => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add _ _ ih₁ ih₂ => simp only [matches'_add, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [matches'_mul, ih₁, ih₂]
  | star _ ih => simp only [matches'_star, ih]

variable [DecidableEq α]

protected theorem deriv {r s : RegularExpression α} (h : ACIEquiv r s) (a : α) :
    ACIEquiv (r.deriv a) (s.deriv a) := by
  induction h with
  | add_assoc r s t => exact add_assoc _ _ _
  | add_comm r s => exact add_comm _ _
  | add_idem r => exact add_idem _
  | refl r => exact refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add _ _ ih₁ ih₂ => exact add ih₁ ih₂
  | mul h₁ h₂ ih₁ ih₂ =>
    rw [deriv_mul_eq, deriv_mul_eq, h₁.matchEpsilon_eq]
    split_ifs
    · exact add (mul ih₁ h₂) ih₂
    · exact mul ih₁ h₂
  | star h ih => exact mul ih (star h)

theorem foldl_deriv {r s : RegularExpression α} (h : ACIEquiv r s) (w : List α) :
    ACIEquiv (w.foldl RegularExpression.deriv r) (w.foldl RegularExpression.deriv s) := by
  induction w generalizing r s with
  | nil => exact h
  | cons a w ih => exact ih (h.deriv a)

end ACIEquiv

/-! ## ACI classes -/

-- The ACI classes of regular expressions.
private abbrev Cls (α : Type*) := Quot (@ACIEquiv α)

private def qsup : Cls α → Cls α → Cls α :=
  Quot.map₂ (· + ·) (fun _ _ _ h ↦ .add (.refl _) h) (fun _ _ _ h ↦ .add h (.refl _))

private theorem qsup_comm (x y : Cls α) : qsup x y = qsup y x := by
  induction x using Quot.ind
  induction y using Quot.ind
  exact Quot.sound (.add_comm _ _)

private theorem qsup_assoc (x y z : Cls α) : qsup (qsup x y) z = qsup x (qsup y z) := by
  induction x using Quot.ind
  induction y using Quot.ind
  induction z using Quot.ind
  exact Quot.sound (.symm (.add_assoc _ _ _))

private theorem qsup_idem (x : Cls α) : qsup x x = x := by
  induction x using Quot.ind
  exact Quot.sound (.add_idem _)

-- The ACI classes form a join-semilattice under the sum.
@[instance_reducible]
private def instSemilatticeSupCls : SemilatticeSup (Cls α) :=
  @SemilatticeSup.mk' _ ⟨qsup⟩ qsup_comm qsup_assoc qsup_idem

attribute [local instance] instSemilatticeSupCls

-- The class of `s * q`, for `s` in a class.
private def qmulR (q : RegularExpression α) : Cls α → Cls α :=
  Quot.map (· * q) fun _ _ h ↦ .mul h (.refl q)

-- `matchEpsilon` on classes.
private def qmatchEpsilon : Cls α → Bool :=
  Quot.lift matchEpsilon fun _ _ h ↦ h.matchEpsilon_eq

private theorem qmatchEpsilon_mk (r : RegularExpression α) :
    qmatchEpsilon (Quot.mk _ r) = r.matchEpsilon :=
  rfl

private theorem finite_finsets_subset {S : Set (Cls α)} (hS : S.Finite) :
    {T : Finset (Cls α) | (T : Set (Cls α)) ⊆ S}.Finite := by
  refine (hS.toFinset.powerset.finite_toSet).subset fun T hT ↦ ?_
  simpa [Set.Finite.subset_toFinset] using hT

section Deriv

variable [DecidableEq α]

-- The derivative on classes.
private def qderiv (a : α) : Cls α → Cls α :=
  Quot.map (·.deriv a) fun _ _ h ↦ h.deriv a

private theorem qderiv_mk (a : α) (r : RegularExpression α) :
    qderiv a (Quot.mk _ r) = Quot.mk _ (r.deriv a) :=
  rfl

private theorem qderiv_sup (a : α) (x y : Cls α) :
    qderiv a (x ⊔ y) = qderiv a x ⊔ qderiv a y := by
  induction x using Quot.ind
  induction y using Quot.ind
  rfl

private theorem map_qderiv_sup (a : α) (u v : WithBot (Cls α)) :
    WithBot.map (qderiv a) (u ⊔ v) = WithBot.map (qderiv a) u ⊔ WithBot.map (qderiv a) v := by
  induction u using WithBot.recBotCoe <;> induction v using WithBot.recBotCoe <;>
    simp [← WithBot.coe_sup, qderiv_sup]

private theorem map_qderiv_finsetSup {ι : Type*} (a : α) (T : Finset ι) (f : ι → Cls α) :
    WithBot.map (qderiv a) (T.sup fun i ↦ (f i : WithBot (Cls α))) =
      T.sup fun i ↦ (qderiv a (f i) : WithBot (Cls α)) :=
  Finset.apply_sup_eq_sup_comp _ (map_qderiv_sup a) rfl

private theorem qderiv_qmulR (a : α) (q : RegularExpression α) (y : Cls α) :
    qderiv a (qmulR q y) =
      if qmatchEpsilon y then qmulR q (qderiv a y) ⊔ Quot.mk _ (q.deriv a)
      else qmulR q (qderiv a y) := by
  induction y using Quot.ind with
  | mk s =>
    change Quot.mk _ ((s * q).deriv a) = _
    rw [deriv_mul_eq, qmatchEpsilon_mk]
    cases s.matchEpsilon <;> rfl

/-! ## Finitely many classes of derivatives -/

-- The classes of the derivatives of `r` by words.
private def classes (r : RegularExpression α) : Set (Cls α) :=
  Set.range fun w : List α ↦ Quot.mk _ (w.foldl deriv r)

private theorem mk_mem_classes (r : RegularExpression α) : Quot.mk _ r ∈ classes r :=
  ⟨[], rfl⟩

private theorem qderiv_mem_classes {r : RegularExpression α} {x : Cls α} (hx : x ∈ classes r)
    (a : α) : qderiv a x ∈ classes r := by
  obtain ⟨w, rfl⟩ := hx
  exact ⟨w ++ [a], by simp [qderiv_mk]⟩

private theorem classes_subset {r : RegularExpression α} {S : Set (Cls α)}
    (h₀ : Quot.mk _ r ∈ S) (h : ∀ x ∈ S, ∀ a, qderiv a x ∈ S) : classes r ⊆ S := by
  rintro _ ⟨w, rfl⟩
  induction w generalizing r with
  | nil => exact h₀
  | cons a w ih => exact ih (h _ h₀ a)

private theorem finite_classes (r : RegularExpression α) : (classes r).Finite := by
  induction r with
  | zero =>
    refine (Set.finite_singleton (Quot.mk _ 0)).subset (classes_subset rfl ?_)
    rintro x rfl a
    rfl
  | epsilon =>
    refine (Set.toFinite {Quot.mk _ 1, Quot.mk _ 0}).subset (classes_subset (by simp) ?_)
    rintro x (rfl | rfl) a <;> simp [qderiv_mk]
  | char b =>
    refine (Set.toFinite {Quot.mk _ (char b), Quot.mk _ 1, Quot.mk _ 0}).subset
      (classes_subset (by simp) ?_)
    rintro x (rfl | rfl | rfl) a
    · by_cases h : b = a
      · subst h
        simp [qderiv_mk]
      · simp [qderiv_mk, deriv_char_of_ne h]
    · simp [qderiv_mk]
    · simp [qderiv_mk]
  | plus p q hp hq =>
    refine (hp.image2 (· ⊔ ·) hq).subset
      (classes_subset ⟨_, mk_mem_classes p, _, mk_mem_classes q, rfl⟩ ?_)
    rintro _ ⟨y, hy, z, hz, rfl⟩ a
    exact ⟨_, qderiv_mem_classes hy a, _, qderiv_mem_classes hz a, (qderiv_sup a y z).symm⟩
  | comp p q hp hq =>
    -- The class of a derivative of `p * q` is the join of the class of `s * q`, for `s` a
    -- derivative of `p`, and of a finite set of classes of derivatives of `q`.
    let Φ : Cls α → Finset (Cls α) → WithBot (Cls α) := fun y T ↦
      (qmulR q y : WithBot (Cls α)) ⊔ T.sup fun t ↦ (t : WithBot (Cls α))
    refine ((hp.image2 Φ (finite_finsets_subset hq)).preimage
      fun _ _ _ _ h ↦ WithBot.coe_injective h).subset (classes_subset ⟨_, mk_mem_classes p, ∅,
        by simp, by simp [Φ]; rfl⟩ ?_)
    rintro x ⟨y, hy, T, hT, hx⟩ a
    have hmap : ((qderiv a x : Cls α) : WithBot (Cls α)) =
        (qderiv a (qmulR q y) : WithBot (Cls α)) ⊔
          T.sup fun t ↦ (qderiv a t : WithBot (Cls α)) := by
      rw [← WithBot.map_coe, ← hx, map_qderiv_sup, WithBot.map_coe, map_qderiv_finsetSup]
    classical
    have hT' : ((T.image (qderiv a) : Finset (Cls α)) : Set (Cls α)) ⊆ classes q := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
      exact qderiv_mem_classes (hT ht) a
    rw [qderiv_qmulR] at hmap
    split_ifs at hmap
    · refine ⟨qderiv a y, qderiv_mem_classes hy a,
        insert (Quot.mk _ (q.deriv a)) (T.image (qderiv a)), ?_, ?_⟩
      · change ((insert _ _ : Finset (Cls α)) : Set (Cls α)) ⊆ classes q
        rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨qderiv_mem_classes (mk_mem_classes q) a, hT'⟩
      · rw [hmap]
        simp only [Φ, Finset.sup_insert, Finset.sup_image, WithBot.coe_sup, sup_assoc]
        rfl
    · refine ⟨qderiv a y, qderiv_mem_classes hy a, T.image (qderiv a), hT', ?_⟩
      rw [hmap]
      simp only [Φ, Finset.sup_image]
      rfl
  | star p hp =>
    -- The class of a derivative of `p*` by a nonempty word is the join of the classes of the
    -- `s * p*`, for a finite set of derivatives `s` of `p`.
    let Ψ : Finset (Cls α) → WithBot (Cls α) := fun T ↦
      T.sup fun t ↦ (qmulR p.star t : WithBot (Cls α))
    refine (((finite_finsets_subset hp).image Ψ).preimage
      (fun _ _ _ _ h ↦ WithBot.coe_injective h) |>.insert (Quot.mk _ p.star)).subset
      (classes_subset (Set.mem_insert _ _) ?_)
    classical
    rintro x hx a
    let U : Cls α → Finset (Cls α) := fun t ↦
      if qmatchEpsilon t then {qderiv a t, qderiv a (Quot.mk _ p)} else {qderiv a t}
    have key : ∀ t : Cls α, ((qderiv a (qmulR p.star t) : Cls α) : WithBot (Cls α)) =
        (U t).sup fun u ↦ (qmulR p.star u : WithBot (Cls α)) := by
      intro t
      simp only [U]
      rw [qderiv_qmulR]
      split_ifs
      · simp only [Finset.sup_insert, Finset.sup_singleton, WithBot.coe_sup]
        rfl
      · simp only [Finset.sup_singleton]
    have hU : ∀ t ∈ classes p, ∀ u ∈ U t, u ∈ classes p := by
      intro t ht u hu
      simp only [U] at hu
      split_ifs at hu
      · rcases Finset.mem_insert.1 hu with rfl | hu
        · exact qderiv_mem_classes ht a
        · rw [Finset.mem_singleton.1 hu]
          exact qderiv_mem_classes (mk_mem_classes p) a
      · rw [Finset.mem_singleton.1 hu]
        exact qderiv_mem_classes ht a
    rcases hx with rfl | ⟨T, hT, hx⟩
    · refine Or.inr ⟨{qderiv a (Quot.mk _ p)}, ?_, ?_⟩
      · intro u hu
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at hu
        rw [hu]
        exact qderiv_mem_classes (mk_mem_classes p) a
      · simp only [Ψ, Finset.sup_singleton]
        rfl
    · refine Or.inr ⟨T.biUnion U, ?_, ?_⟩
      · intro u hu
        obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.1 hu
        exact hU t (hT ht) u hu
      · rw [← WithBot.map_coe, ← hx]
        simp only [Ψ, Finset.sup_biUnion, map_qderiv_finsetSup, key]

theorem finite_range_quot_mk_foldl_deriv (r : RegularExpression α) :
    (Set.range fun w : List α ↦ Quot.mk ACIEquiv (w.foldl deriv r)).Finite :=
  finite_classes r

/-! ## Derivatives by words and matching -/

-- Reading a word on classes.
private def qfold (w : List α) (x : Cls α) : Cls α :=
  w.foldl (fun x a ↦ qderiv a x) x

private theorem mk_foldl_deriv (w : List α) (r : RegularExpression α) :
    (Quot.mk _ (w.foldl deriv r) : Cls α) = qfold w (Quot.mk _ r) := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih => exact ih (r.deriv a)

private theorem rmatch_eq_matchEpsilon_foldl (r : RegularExpression α) (w : List α) :
    r.rmatch w = (w.foldl deriv r).matchEpsilon := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih => exact ih (r.deriv a)

private theorem matchEpsilon_foldl_deriv_iff (r : RegularExpression α) (w : List α) :
    (w.foldl deriv r).matchEpsilon = true ↔ w ∈ r.matches' := by
  rw [← rmatch_eq_matchEpsilon_foldl, rmatch_iff_matches']

/-! ## The derivatives of `a*` -/

-- The number of nodes of a regular expression.
private def size : RegularExpression α → ℕ
  | 0 => 1
  | 1 => 1
  | char _ => 1
  | p + q => size p + size q + 1
  | p * q => size p + size q + 1
  | star p => size p + 1

theorem injective_foldl_deriv_replicate_star_char (a : α) :
    Function.Injective fun n : ℕ ↦ (List.replicate n a).foldl deriv (char a).star := by
  set D : ℕ → RegularExpression α := fun n ↦ (List.replicate n a).foldl deriv (char a).star
    with hD
  have hstep : ∀ n, D (n + 1) = (D n).deriv a := fun n ↦ by
    simp only [hD, List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h1 : D 1 = 1 * (char a).star := by
    rw [hstep]
    simp [hD]
  have h2 : ∀ n, D (n + 2) = 0 * (char a).star + D (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [hstep, h1, deriv_mul_eq]
      simp [matchEpsilon]
    | succ n ih =>
      calc D (n + 1 + 2) = (D (n + 2)).deriv a := hstep (n + 2)
        _ = (0 * (char a).star + D (n + 1)).deriv a := by rw [ih]
        _ = 0 * (char a).star + (D (n + 1)).deriv a := by
          rw [deriv_add, deriv_mul_eq]
          simp [matchEpsilon]
        _ = 0 * (char a).star + D (n + 1 + 1) := by rw [hstep (n + 1)]
  have hlt : ∀ n, size (D n) < size (D (n + 1)) := by
    intro n
    cases n with
    | zero =>
      rw [h1]
      simp [hD, size]
    | succ n =>
      rw [h2]
      simp only [size]
      omega
  exact fun m n h ↦ (strictMono_nat_of_lt_succ hlt).injective (congrArg size h)

/-! ## Comparing derivative automata -/

private theorem matchEpsilon_foldl_take_append_drop {r : RegularExpression α} {w : List α}
    {i j : ℕ}
    (h : (Quot.mk _ ((w.take i).foldl deriv r) : Cls α) = Quot.mk _ ((w.take j).foldl deriv r)) :
    ((w.take i ++ w.drop j).foldl deriv r).matchEpsilon = (w.foldl deriv r).matchEpsilon := by
  rw [← qmatchEpsilon_mk, ← qmatchEpsilon_mk, List.foldl_append, mk_foldl_deriv (w.drop j), h,
    ← mk_foldl_deriv, ← List.foldl_append, List.take_append_drop]

-- A word at least as long as the number of pairs of classes has a strictly shorter subword
-- along which the derivatives of `r` and of `s` agree with those along it on `matchEpsilon`.
private theorem exists_shorter_word {r s : RegularExpression α} (w : List α)
    (hw : (classes r).ncard * (classes s).ncard ≤ w.length) :
    ∃ v : List α, v.length < w.length ∧
      (v.foldl deriv r).matchEpsilon = (w.foldl deriv r).matchEpsilon ∧
      (v.foldl deriv s).matchEpsilon = (w.foldl deriv s).matchEpsilon := by
  classical
  let f : ℕ → Cls α × Cls α := fun i ↦
    (Quot.mk _ ((w.take i).foldl deriv r), Quot.mk _ ((w.take i).foldl deriv s))
  have cut : ∀ i j, i < j → j ≤ w.length → f i = f j → ∃ v : List α, v.length < w.length ∧
      (v.foldl deriv r).matchEpsilon = (w.foldl deriv r).matchEpsilon ∧
      (v.foldl deriv s).matchEpsilon = (w.foldl deriv s).matchEpsilon := by
    intro i j hij hj hf
    refine ⟨w.take i ++ w.drop j, ?_, matchEpsilon_foldl_take_append_drop (congrArg Prod.fst hf),
      matchEpsilon_foldl_take_append_drop (congrArg Prod.snd hf)⟩
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  let t : Finset (Cls α × Cls α) := (finite_classes r).toFinset ×ˢ (finite_classes s).toFinset
  have hcard : t.card < (Finset.range (w.length + 1)).card := by
    rw [Finset.card_product, Finset.card_range, ← Set.ncard_eq_toFinset_card _ (finite_classes r),
      ← Set.ncard_eq_toFinset_card _ (finite_classes s)]
    omega
  have hmaps : Set.MapsTo f (Finset.range (w.length + 1)) t := by
    intro i _
    simp only [t, Finset.coe_product, Set.Finite.coe_toFinset, Set.mem_prod]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  obtain ⟨i, hi, j, hj, hne, hfij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact cut i j h (by omega) hfij
  · exact cut j i h (by omega) hfij.symm

private theorem matchEpsilon_foldl_eq_of_forall_length_lt {r s : RegularExpression α}
    (h : ∀ w : List α, w.length < (classes r).ncard * (classes s).ncard →
      (w.foldl deriv r).matchEpsilon = (w.foldl deriv s).matchEpsilon) :
    ∀ (n : ℕ) (w : List α), w.length = n →
      (w.foldl deriv r).matchEpsilon = (w.foldl deriv s).matchEpsilon := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn
    by_cases hw : w.length < (classes r).ncard * (classes s).ncard
    · exact h w hw
    · obtain ⟨v, hv, hr, hs⟩ := exists_shorter_word w (not_lt.1 hw)
      rw [← hr, ← hs]
      exact ih v.length (hn ▸ hv) v rfl

/-! ## The theorem -/

/-- **A regular expression has finitely many derivatives modulo ACI** (Brzozowski). Let $r$ be a
regular expression over an alphabet $\alpha$ with decidable equality, finite or not, and let
$\sim$ be ACI equivalence (`RegularExpression.ACIEquiv`), the least congruence on regular
expressions that makes $+$ associative, commutative and idempotent. Extend the Brzozowski
derivative $\partial_a$ (`RegularExpression.deriv`) to words by $\partial_\varepsilon s = s$ and
$\partial_{wa} s = \partial_a(\partial_w s)$, and let
$D(s) = \{[\partial_w s]_\sim : w \in \alpha^*\}$ be the set of the $\sim$-classes of the
derivatives of $s$ by words. Then:

* the set $D(r)$ is finite;
* $\sim$-equivalent expressions have the same language, and $s \sim t$ implies
  $\partial_a s \sim \partial_a t$ for every letter $a$;
* there is a deterministic automaton over $\alpha$ whose states are the elements of $D(r)$, with
  initial state $[r]_\sim$, a transition from $[s]_\sim$ to $[\partial_a s]_\sim$ on each letter
  $a$, and accepting states the classes $[s]_\sim$ with $\mathrm{matchEpsilon}(s)$, that is,
  whose language contains the empty word; it accepts exactly the language $L(r)$ of $r$;
* for every letter $a$, the derivatives $\partial_{a^n}(a^*)$ for $n \in \mathbb{N}$ are pairwise
  distinct regular expressions;
* for every regular expression $s$, $L(r) = L(s)$ exactly when the automata of $r$ and of $s$
  above agree on acceptance along every word shorter than the product $|D(r)| \cdot |D(s)|$ of
  their numbers of states, that is, when
  $\mathrm{matchEpsilon}(\partial_w r) = \mathrm{matchEpsilon}(\partial_w s)$ for every word $w$
  of length less than $|D(r)| \cdot |D(s)|$. Over a finite alphabet these words are finitely
  many; over an infinite one they need not be.

Source: T. Nipkow and D. Traytel, "Unified decision procedures for regular expression
equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558,
Springer, 2014, Section 4.1 (ACI equivalence, the finiteness theorem, the preservation
properties, the interpretation $D_\sim$ and the example of $a^*$) and Section 3 (language
equivalence as agreement on acceptance at the states of the product automaton), crediting
J. A. Brzozowski, "Derivatives of regular expressions", Journal of the ACM 11 (1964). -/
theorem finite_derivatives_modulo_aci (r : RegularExpression α) :
    let D : RegularExpression α → Set (Quot (@ACIEquiv α)) :=
      fun s ↦ Set.range fun w : List α ↦ Quot.mk ACIEquiv (w.foldl deriv s)
    (D r).Finite ∧
    (∀ s t : RegularExpression α, ACIEquiv s t → s.matches' = t.matches') ∧
    (∀ (s t : RegularExpression α) (a : α), ACIEquiv s t → ACIEquiv (s.deriv a) (t.deriv a)) ∧
    (∃ M : DFA α (D r), (M.start : Quot (@ACIEquiv α)) = Quot.mk ACIEquiv r ∧
      (∀ (q : D r) (a : α) (s : RegularExpression α),
        (q : Quot (@ACIEquiv α)) = Quot.mk ACIEquiv s →
          (M.step q a : Quot (@ACIEquiv α)) = Quot.mk ACIEquiv (s.deriv a)) ∧
      (∀ (q : D r) (s : RegularExpression α), (q : Quot (@ACIEquiv α)) = Quot.mk ACIEquiv s →
        (q ∈ M.accept ↔ s.matchEpsilon)) ∧
      M.accepts = r.matches') ∧
    (∀ a : α, Function.Injective fun n : ℕ ↦ (List.replicate n a).foldl deriv (char a).star) ∧
    ∀ s : RegularExpression α, r.matches' = s.matches' ↔
      ∀ w : List α, w.length < (D r).ncard * (D s).ncard →
        (w.foldl deriv r).matchEpsilon = (w.foldl deriv s).matchEpsilon := by
  intro D
  refine ⟨finite_classes r, fun _ _ h ↦ h.matches'_eq, fun _ _ a h ↦ h.deriv a, ?_,
    injective_foldl_deriv_replicate_star_char, fun s ↦ ⟨fun hrs w _ ↦ ?_, fun h ↦ ?_⟩⟩
  · let M : DFA α (D r) :=
      { step := fun q a ↦ ⟨qderiv a q, qderiv_mem_classes q.2 a⟩
        start := ⟨Quot.mk _ r, mk_mem_classes r⟩
        accept := {q | qmatchEpsilon q.1} }
    have hev : ∀ (w : List α) (q : D r), (M.evalFrom q w : Cls α) = qfold w q := by
      intro w
      induction w with
      | nil => intro q; rfl
      | cons a w ih => intro q; rw [DFA.evalFrom_cons, ih]; rfl
    refine ⟨M, rfl, fun q a s hq ↦ ?_, fun q s hq ↦ ?_, ?_⟩
    · change qderiv a q = _
      rw [hq]
      rfl
    · change qmatchEpsilon q.1 = true ↔ _
      rw [hq]
      rfl
    · ext w
      rw [DFA.mem_accepts, ← matchEpsilon_foldl_deriv_iff]
      change qmatchEpsilon (M.evalFrom M.start w : Cls α) = true ↔ _
      rw [hev, ← qmatchEpsilon_mk, mk_foldl_deriv]
  · rw [Bool.eq_iff_iff, matchEpsilon_foldl_deriv_iff, matchEpsilon_foldl_deriv_iff, hrs]
  · ext w
    rw [← matchEpsilon_foldl_deriv_iff, ← matchEpsilon_foldl_deriv_iff,
      matchEpsilon_foldl_eq_of_forall_length_lt h _ w rfl]

end Deriv

end RegularExpression
