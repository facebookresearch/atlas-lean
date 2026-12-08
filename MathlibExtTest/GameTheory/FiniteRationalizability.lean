/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FiniteRationalizability
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-!
# Tests for finite rationalizability and strict deletion schedules

The concrete game has a row player with actions `T, M, B` and a column player with actions
`L, R`. Row utilities are `T = (4, 0)`, `M = (0, 4)`, `B = (1, 1)` against `(L, R)`; column
utilities against `(T, M, B)` are `L = (1, 1, 3)` and `R = (2, 2, 0)`.
No pure action strictly dominates `B`, but the half-half mixture of `T` and `M` does. Deleting
`B`, then `L`, then `T` is a legal schedule of three steps, which attains the bound
`(3 - 1) + (2 - 1)`, and ends at `{M} × {R}`, the rationalizable family.
-/

open MathlibExt.GameTheory MathlibExt.GameTheory.StrategicGame Convexity

namespace FiniteRationalizabilityTest

/-- Action sets: three rows and two columns. -/
def A : Fin 2 → Type
  | 0 => Fin 3
  | 1 => Fin 2

instance instFintypeA : ∀ i, Fintype (A i)
  | 0 => inferInstanceAs (Fintype (Fin 3))
  | 1 => inferInstanceAs (Fintype (Fin 2))

instance instDecidableEqA : ∀ i, DecidableEq (A i)
  | 0 => inferInstanceAs (DecidableEq (Fin 3))
  | 1 => inferInstanceAs (DecidableEq (Fin 2))

def T : A 0 := (0 : Fin 3)
def M : A 0 := (1 : Fin 3)
def B : A 0 := (2 : Fin 3)
def L : A 1 := (0 : Fin 2)
def R : A 1 := (1 : Fin 2)

theorem T_ne_M : T ≠ M := by decide
theorem T_ne_B : T ≠ B := by decide
theorem M_ne_B : M ≠ B := by decide
theorem L_ne_R : L ≠ R := by decide

theorem A0_cases (b : A 0) : b = T ∨ b = M ∨ b = B := by
  revert b; decide

theorem A1_cases (c : A 1) : c = L ∨ c = R := by
  revert c; decide

theorem sum_A0 (f : A 0 → ℝ) : ∑ b, f b = f T + f M + f B :=
  Fin.sum_univ_three (f := f)

theorem sum_A1 (f : A 1 → ℝ) : ∑ c, f c = f L + f R :=
  Fin.sum_univ_two (f := f)

/-- Row utilities. -/
def rowPay (r : A 0) (c : A 1) : ℝ := (![![4, 0], ![0, 4], ![1, 1]] : Fin 3 → Fin 2 → ℝ) r c

/-- Column utilities. -/
def colPay (r : A 0) (c : A 1) : ℝ := (![![1, 2], ![1, 2], ![3, 0]] : Fin 3 → Fin 2 → ℝ) r c

@[simp] theorem rowPay_T_L : rowPay T L = 4 := rfl
@[simp] theorem rowPay_T_R : rowPay T R = 0 := rfl
@[simp] theorem rowPay_M_L : rowPay M L = 0 := rfl
@[simp] theorem rowPay_M_R : rowPay M R = 4 := rfl
@[simp] theorem rowPay_B_L : rowPay B L = 1 := rfl
@[simp] theorem rowPay_B_R : rowPay B R = 1 := rfl
@[simp] theorem colPay_T_L : colPay T L = 1 := rfl
@[simp] theorem colPay_T_R : colPay T R = 2 := rfl
@[simp] theorem colPay_M_L : colPay M L = 1 := rfl
@[simp] theorem colPay_M_R : colPay M R = 2 := rfl
@[simp] theorem colPay_B_L : colPay B L = 3 := rfl
@[simp] theorem colPay_B_R : colPay B R = 0 := rfl

/-- The profile with row `r` and column `c`. -/
def prof (r : A 0) (c : A 1) : ∀ i, A i
  | 0 => r
  | 1 => c

/-- The game. -/
def G : StrategicGame (Fin 2) A where
  payoff i σ := match i with
    | 0 => rowPay (σ 0) (σ 1)
    | 1 => colPay (σ 0) (σ 1)
  strategy_nonempty i := match i with
    | 0 => ⟨T⟩
    | 1 => ⟨L⟩

theorem payoff_row_update (σ : ∀ i, A i) (b : A 0) :
    G.payoff 0 (Function.update σ 0 b) = rowPay b (σ 1) := by
  simp [G]

theorem payoff_col_update (σ : ∀ i, A i) (c : A 1) :
    G.payoff 1 (Function.update σ 1 c) = colPay (σ 0) c := by
  simp [G]

theorem sum_single_mul {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    ∑ b, (StdSimplex.single (R := ℝ) a).weights b * f b = f a := by
  simp [StdSimplex.weights_single, Finsupp.single_apply]

/-- Weights of the half-half mixture of `T` and `M`. -/
noncomputable def halfTMWeights (b : A 0) : ℝ := if b = B then 0 else 1 / 2

/-- The half-half mixture of `T` and `M`. -/
noncomputable def halfTM : StdSimplex ℝ (A 0) :=
  StdSimplex.ofWeights halfTMWeights
    (fun b ↦ by unfold halfTMWeights; split_ifs <;> norm_num)
    (by rw [sum_A0]; simp [halfTMWeights, T_ne_B, M_ne_B]; norm_num)

theorem halfTM_weights (b : A 0) : halfTM.weights b = halfTMWeights b :=
  StdSimplex.ofWeights_weights _ _ _ b

/-! ### Pure deletion stalls, mixed deletion removes `B` -/

/-- Pure-only deletion stalls: no row is strictly dominated by a pure row. -/
theorem no_pure_strict_dominance_row (a b : A 0) :
    ¬ G.IsStrictlyDominatedByMixed 0 a (StdSimplex.single b) := by
  intro h
  have hL := h (prof a L) (by simp)
  have hR := h (prof a R) (by simp)
  rw [sum_single_mul] at hL hR
  simp only [payoff_row_update, neg_lt_neg_iff, prof] at hL hR
  rcases A0_cases a with rfl | rfl | rfl <;> rcases A0_cases b with rfl | rfl | rfl <;>
    simp only [rowPay_T_L, rowPay_T_R, rowPay_M_L, rowPay_M_R, rowPay_B_L, rowPay_B_R] at hL hR <;>
    linarith

/-- Pure-only deletion stalls: no column is strictly dominated by a pure column. -/
theorem no_pure_strict_dominance_col (a b : A 1) :
    ¬ G.IsStrictlyDominatedByMixed 1 a (StdSimplex.single b) := by
  intro h
  have hT := h (prof T a) (by simp)
  have hB := h (prof B a) (by simp)
  rw [sum_single_mul] at hT hB
  simp only [payoff_col_update, neg_lt_neg_iff, prof] at hT hB
  rcases A1_cases a with rfl | rfl <;> rcases A1_cases b with rfl | rfl <;>
    simp only [colPay_T_L, colPay_T_R, colPay_B_L, colPay_B_R] at hT hB <;> linarith

/-- The half-half mixture of `T` and `M` strictly dominates `B`. -/
theorem halfTM_dominates_B : G.IsStrictlyDominatedByMixed 0 B halfTM := by
  intro σ _
  simp only [payoff_row_update, sum_A0, halfTM_weights, halfTMWeights, T_ne_B, M_ne_B,
    ↓reduceIte]
  rcases A1_cases (σ 1) with h | h <;> rw [h] <;> norm_num

/-- Hence `B` is a best reply to no joint belief at all. -/
example (μ : StdSimplex ℝ (OpponentProfile A 0)) : ¬ G.IsBestResponseToBelief 0 μ Set.univ B :=
  G.not_isBestResponseToBelief_of_isStrictlyDominatedByMixed (X := ⊤) halfTM_dominates_B
    (fun _ _ _ ↦ Set.mem_univ _)

/-! ### A legal schedule of three steps -/

/-- Families of surviving actions. -/
def fam (r : Set (A 0)) (c : Set (A 1)) : ∀ i, Set (A i)
  | 0 => r
  | 1 => c

def X0 : ∀ i, Set (A i) := ⊤
def X1 : ∀ i, Set (A i) := fam {T, M} Set.univ
def X2 : ∀ i, Set (A i) := fam {T, M} {R}
def X3 : ∀ i, Set (A i) := fam {M} {R}

theorem step01 : G.IsStrictDeletionStep X0 X1 := by
  refine ⟨le_top, fun h ↦ ?_, fun i ↦ ?_⟩
  · have hB : B ∈ X1 0 := by rw [h]; trivial
    simp [X1, fam, T_ne_B.symm, M_ne_B.symm] at hB
  · match i with
    | 0 =>
      intro a _ ha
      have haB : a = B := by
        rcases A0_cases a with rfl | rfl | rfl <;> simp [X1, fam] at ha ⊢
      subst haB
      exact ⟨halfTM, fun _ _ ↦ trivial, fun σ _ ↦ halfTM_dominates_B σ (by simp)⟩
    | 1 =>
      intro a _ ha
      exact absurd trivial ha

theorem step12 : G.IsStrictDeletionStep X1 X2 := by
  refine ⟨fun i ↦ ?_, fun h ↦ ?_, fun i ↦ ?_⟩
  · match i with
    | 0 => exact le_rfl
    | 1 => exact Set.subset_univ _
  · have hL : L ∈ X2 1 := by rw [h]; trivial
    simp [X2, fam, L_ne_R] at hL
  · match i with
    | 0 =>
      intro a ha ha'
      exact absurd ha ha'
    | 1 =>
      intro a _ ha
      have haL : a = L := by
        rcases A1_cases a with rfl | rfl <;> simp [X2, fam] at ha ⊢
      subst haL
      refine ⟨StdSimplex.single R, fun _ _ ↦ trivial, fun σ hσ ↦ ?_⟩
      have h0 : σ 0 ∈ ({T, M} : Set (A 0)) := hσ 0 (by decide)
      rw [sum_single_mul]
      simp only [payoff_col_update, neg_lt_neg_iff]
      rcases h0 with h | h <;> rw [h] <;> norm_num

theorem step23 : G.IsStrictDeletionStep X2 X3 := by
  refine ⟨fun i ↦ ?_, fun h ↦ ?_, fun i ↦ ?_⟩
  · match i with
    | 0 => exact fun x hx ↦ (show x = M from hx) ▸ Set.mem_insert_of_mem _ rfl
    | 1 => exact le_rfl
  · have hT : T ∈ X3 0 := by rw [h]; simp [X2, fam]
    simp [X3, fam, T_ne_M] at hT
  · match i with
    | 0 =>
      intro a ha ha'
      have haT : a = T := by
        rcases A0_cases a with rfl | rfl | rfl <;>
          simp [X2, X3, fam, T_ne_B.symm, M_ne_B.symm] at ha ha' ⊢
      subst haT
      refine ⟨StdSimplex.single M, fun b hb ↦ ?_, fun σ hσ ↦ ?_⟩
      · have : b = M := by
          by_contra hne
          exact hb (by simp [StdSimplex.weights_single, Ne.symm hne])
        rw [this]; simp [X2, fam]
      · have h1 : σ 1 ∈ ({R} : Set (A 1)) := hσ 1 (by decide)
        rw [Set.mem_singleton_iff] at h1
        rw [sum_single_mul]
        simp only [payoff_row_update, neg_lt_neg_iff, h1]
        norm_num
    | 1 =>
      intro a ha ha'
      exact absurd ha ha'

/-! ### Survivor-supported dominators suffice on reached states -/

theorem reach2 : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X2 :=
  (Relation.ReflTransGen.single step01).tail step12

/-- In `X2 = {T, M} × {R}` the deleted row `B` strictly beats `T` against `R`. -/
theorem single_B_dominates_T_on_X2 :
    G.IsStrictlyDominatedByMixed 0 T (StdSimplex.single B) X2 := by
  intro σ hσ
  have h1 : σ 1 ∈ ({R} : Set (A 1)) := hσ 1 (by decide)
  rw [Set.mem_singleton_iff] at h1
  rw [sum_single_mul]
  simp only [payoff_row_update, neg_lt_neg_iff, h1]
  norm_num

/-- The corollary turns the dominator `B`, which is no longer available, into one supported on the
surviving rows `{T, M}`. -/
example : G.IsStrictlyDominatedIn X2 0 T :=
  G.isStrictlyDominatedIn_of_isStrictlyDominatedByMixed_of_reflTransGen reach2
    (show T ∈ ({T, M} : Set (A 0)) from Or.inl rfl) single_B_dominates_T_on_X2

/-- The equivalence form of the corollary. -/
example : G.IsStrictlyDominatedIn X2 0 T ↔
    ∃ q : StdSimplex ℝ (A 0), G.IsStrictlyDominatedByMixed 0 T q X2 :=
  G.isStrictlyDominatedIn_iff_exists_isStrictlyDominatedByMixed_of_reflTransGen reach2
    (show T ∈ ({T, M} : Set (A 0)) from Or.inl rfl)

theorem X3_nonempty : ∀ j, (X3 j).Nonempty
  | 0 => ⟨M, rfl⟩
  | 1 => ⟨R, rfl⟩

theorem terminal3 : G.IsStrictDeletionTerminal X3 := by
  intro i
  match i with
  | 0 =>
    intro a ha
    rw [show a = M from ha]
    exact G.not_isStrictlyDominatedIn_of_eq_singleton X3_nonempty rfl
  | 1 =>
    intro a ha
    rw [show a = R from ha]
    exact G.not_isStrictlyDominatedIn_of_eq_singleton X3_nonempty rfl

theorem reach3 : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X3 :=
  ((Relation.ReflTransGen.single step01).tail step12).tail step23

/-- The rationalizable family is `{M} × {R}`. -/
theorem rationalizableSet_eq : G.rationalizableSet = X3 :=
  (G.eq_rationalizableSet_of_isStrictDeletionTerminal reach3 terminal3).symm

/-- Never-best-reply elimination reaches the same family after `(3 - 1) + (2 - 1)` rounds. -/
example : G.neverBestReplyIter 3 = X3 := by
  rw [G.neverBestReplyIter_eq_rationalizableSet (by decide), rationalizableSet_eq]

/-- The schedule has three steps, which is exactly the bound `∑ i, (|A i| - 1)`. -/
example : ∑ i, (Fintype.card (A i) - 1) = 3 := by decide

/-- Every terminal state reachable by legal steps from the whole game, whatever the order and
the batches, is `{M} × {R}`. -/
example {X : ∀ i, Set (A i)} (h : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X)
    (hX : G.IsStrictDeletionTerminal X) : X = X3 :=
  G.eq_of_isStrictDeletionTerminal h hX reach3 terminal3

/-! ### Survivor counts along the schedule

The counts `5, 4, 3, 2` drop by one at each of the three steps. -/

theorem ncard_univ_A0 : (Set.univ : Set (A 0)).ncard = 3 := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]; rfl

theorem ncard_univ_A1 : (Set.univ : Set (A 1)).ncard = 2 := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]; rfl

theorem survivorCount_X0 : FiniteRationalizability.survivorCount X0 = 5 := by
  simp only [FiniteRationalizability.survivorCount, Fin.sum_univ_two]
  change (Set.univ : Set (A 0)).ncard + (Set.univ : Set (A 1)).ncard = 5
  rw [ncard_univ_A0, ncard_univ_A1]

theorem survivorCount_X1 : FiniteRationalizability.survivorCount X1 = 4 := by
  simp only [FiniteRationalizability.survivorCount, Fin.sum_univ_two]
  change ({T, M} : Set (A 0)).ncard + (Set.univ : Set (A 1)).ncard = 4
  rw [Set.ncard_pair T_ne_M, ncard_univ_A1]

theorem survivorCount_X2 : FiniteRationalizability.survivorCount X2 = 3 := by
  simp only [FiniteRationalizability.survivorCount, Fin.sum_univ_two]
  change ({T, M} : Set (A 0)).ncard + ({R} : Set (A 1)).ncard = 3
  rw [Set.ncard_pair T_ne_M, Set.ncard_singleton]

theorem survivorCount_X3 : FiniteRationalizability.survivorCount X3 = 2 := by
  simp only [FiniteRationalizability.survivorCount, Fin.sum_univ_two]
  change ({M} : Set (A 0)).ncard + ({R} : Set (A 1)).ncard = 2
  rw [Set.ncard_singleton, Set.ncard_singleton]

/-! ### Best replies must range over all original actions -/

def Y : ∀ i, Set (A i) := fam {B} {L}

/-- With best replies taken only inside the family, `{B} × {L}` would justify itself. -/
theorem Y_restricted_justified :
    ∀ i, ∀ a ∈ Y i, ∃ μ : StdSimplex ℝ (OpponentProfile A i),
      IsBeliefWithin μ Y ∧ G.IsBestResponseToBelief i μ (Y i) a := by
  have hmem : ∀ j, prof B L j ∈ Y j
    | 0 => rfl
    | 1 => rfl
  intro i a ha
  refine ⟨StdSimplex.single (fun j : {j // j ≠ i} ↦ prof B L j.1), fun τ hτ j ↦ ?_,
    fun b hb ↦ ?_⟩
  · have : τ = fun j : {j // j ≠ i} ↦ prof B L j.1 := by
      by_contra hne
      exact hτ (by simp [StdSimplex.weights_single, Ne.symm hne])
    rw [this]
    exact hmem j.1
  · match i with
    | 0 => rw [show b = B from hb, show a = B from ha]
    | 1 => rw [show b = L from hb, show a = L from ha]

/-- But `B` is not rationalizable: it is a best reply among all actions to no belief. -/
theorem B_not_rationalizable : ¬ G.IsRationalizable 0 B := by
  intro h
  have : B ∈ G.rationalizableSet 0 := h
  rw [rationalizableSet_eq] at this
  exact M_ne_B (show B = M from this).symm

example : ¬ G.IsSelfJustifying Y := fun h ↦
  B_not_rationalizable ⟨Y, h, rfl⟩

/-! ### Exercise: classify the row `(c, c)` by `max (3p) (3 - 3p)`

Rows `T = (3, 0)`, `M = (0, 3)` and `B = (c, c)` against columns `(L, R)`. The row `B` is a best
reply to some belief exactly when `3 / 2 ≤ c`; for `c < 3 / 2` the half-half mixture of `T` and
`M` strictly dominates it, and at `c = 3 / 2` it survives as a best reply. -/

/-- Row utilities of the parametric game. -/
noncomputable def rowPayC (c : ℝ) (r : A 0) (k : A 1) : ℝ :=
  if r = T then (if k = L then 3 else 0) else if r = M then (if k = L then 0 else 3) else c

/-- The parametric game; the column player's utility is identically zero. -/
noncomputable def Gc (c : ℝ) : StrategicGame (Fin 2) A where
  payoff i σ := match i with
    | 0 => rowPayC c (σ 0) (σ 1)
    | 1 => 0
  strategy_nonempty i := match i with
    | 0 => ⟨T⟩
    | 1 => ⟨L⟩

theorem Gc_payoff_row_update (c : ℝ) (σ : ∀ i, A i) (b : A 0) :
    (Gc c).payoff 0 (Function.update σ 0 b) = rowPayC c b (σ 1) := by
  simp [Gc]

theorem exists_bestReply_B_iff (c : ℝ) :
    (∃ μ : StdSimplex ℝ (OpponentProfile A 0), (Gc c).IsBestResponseToBelief 0 μ Set.univ B) ↔
      3 / 2 ≤ c := by
  rw [(Gc c).exists_isBestResponseToBelief_univ_iff_not_exists_isStrictlyDominatedByMixed]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    refine h ⟨halfTM, fun σ _ ↦ ?_⟩
    simp only [Gc_payoff_row_update, sum_A0, halfTM_weights, halfTMWeights, rowPayC, T_ne_B,
      M_ne_B, T_ne_M.symm, M_ne_B.symm, T_ne_B.symm, ↓reduceIte]
    rcases A1_cases (σ 1) with h1 | h1 <;> simp [h1, L_ne_R.symm] <;> linarith
  · rintro hc ⟨q, hq⟩
    have hL := hq (prof B L) (by simp)
    have hR := hq (prof B R) (by simp)
    simp only [Gc_payoff_row_update, sum_A0, rowPayC, T_ne_M.symm, M_ne_B.symm, T_ne_B.symm,
      L_ne_R.symm, ↓reduceIte, prof] at hL hR
    have htot := q.total_of_fintype
    rw [sum_A0] at htot
    have h0 := q.weights_nonneg T
    have h1 := q.weights_nonneg M
    have h2 := q.weights_nonneg B
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (add_nonneg h0 h1)]

/-! ### Exercise: correlated versus independent beliefs with two opponents

Player `0` has actions `U, D, Mid, N`; players `1` and `2` each choose `L` or `R`. Player `0`
earns `8` from `U` at `(L, L)`, `8` from `D` at `(R, R)`, `4` from `Mid` at `(L, L)` and at
`(R, R)`, and `3` from `N` everywhere; all other entries are `0`. Against the correlated belief
putting `1/2` on `(L, L)` and on `(R, R)`, `Mid` is a best reply. Against every independent belief,
the product of two marginals, some action does strictly better than `Mid`. -/

/-- Action sets of the three-player game. -/
def S3 : Fin 3 → Type
  | 0 => Fin 4
  | 1 => Fin 2
  | 2 => Fin 2

instance instFintypeS3 : ∀ i, Fintype (S3 i)
  | 0 => inferInstanceAs (Fintype (Fin 4))
  | 1 => inferInstanceAs (Fintype (Fin 2))
  | 2 => inferInstanceAs (Fintype (Fin 2))

instance instDecidableEqS3 : ∀ i, DecidableEq (S3 i)
  | 0 => inferInstanceAs (DecidableEq (Fin 4))
  | 1 => inferInstanceAs (DecidableEq (Fin 2))
  | 2 => inferInstanceAs (DecidableEq (Fin 2))

def U : S3 0 := (0 : Fin 4)
def D : S3 0 := (1 : Fin 4)
def Mid : S3 0 := (2 : Fin 4)
def N : S3 0 := (3 : Fin 4)
def L1 : S3 1 := (0 : Fin 2)
def R1 : S3 1 := (1 : Fin 2)
def L2 : S3 2 := (0 : Fin 2)
def R2 : S3 2 := (1 : Fin 2)

theorem S30_cases (a : S3 0) : a = U ∨ a = D ∨ a = Mid ∨ a = N := by
  revert a; decide

theorem D_ne_U : D ≠ U := by decide
theorem Mid_ne_U : Mid ≠ U := by decide
theorem Mid_ne_D : Mid ≠ D := by decide
theorem N_ne_U : N ≠ U := by decide
theorem N_ne_D : N ≠ D := by decide
theorem N_ne_Mid : N ≠ Mid := by decide
theorem L1_ne_R1 : L1 ≠ R1 := by decide
theorem L2_ne_R2 : L2 ≠ R2 := by decide

theorem sum_S31 (f : S3 1 → ℝ) : ∑ x, f x = f L1 + f R1 := Fin.sum_univ_two (f := f)
theorem sum_S32 (f : S3 2 → ℝ) : ∑ y, f y = f L2 + f R2 := Fin.sum_univ_two (f := f)

/-- Player `0`'s utility from action `a` when players `1` and `2` play `x` and `y`. -/
noncomputable def u0 (a : S3 0) (x : S3 1) (y : S3 2) : ℝ :=
  if a = U then (if x = L1 ∧ y = L2 then 8 else 0)
  else if a = D then (if x = R1 ∧ y = R2 then 8 else 0)
  else if a = Mid then (if (x = L1 ∧ y = L2) ∨ (x = R1 ∧ y = R2) then 4 else 0)
  else 3

/-- The three-player game; players `1` and `2` are indifferent. -/
noncomputable def G3 : StrategicGame (Fin 3) S3 where
  payoff i σ := match i with
    | 0 => u0 (σ 0) (σ 1) (σ 2)
    | 1 => 0
    | 2 => 0
  strategy_nonempty i := match i with
    | 0 => ⟨U⟩
    | 1 => ⟨L1⟩
    | 2 => ⟨L2⟩

/-- The opponents' profile in which player `1` plays `x` and player `2` plays `y`. -/
def toProfile (xy : S3 1 × S3 2) : OpponentProfile S3 0 := fun j ↦
  match j with
  | ⟨0, h⟩ => absurd rfl h
  | ⟨1, _⟩ => xy.1
  | ⟨2, _⟩ => xy.2

theorem toProfile_injective : Function.Injective toProfile := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have h1 := congrFun h ⟨1, by decide⟩
  have h2 := congrFun h ⟨2, by decide⟩
  exact Prod.ext h1 h2

theorem payoff0_toProfile (xy : S3 1 × S3 2) (a : S3 0) :
    G3.payoff 0 ((Equiv.piSplitAt 0 S3).symm (a, toProfile xy)) = u0 a xy.1 xy.2 := by
  simp [G3, Equiv.piSplitAt, toProfile]

theorem beliefPayoff_map (ν : StdSimplex ℝ (S3 1 × S3 2)) (a : S3 0) :
    G3.beliefPayoff 0 (ν.map toProfile) a =
      ν.weights (L1, L2) * u0 a L1 L2 + ν.weights (L1, R2) * u0 a L1 R2 +
      (ν.weights (R1, L2) * u0 a R1 L2 + ν.weights (R1, R2) * u0 a R1 R2) := by
  let g := fun τ => G3.payoff 0 ((Equiv.piSplitAt 0 S3).symm (a, τ))
  have h : (∑ τ, (ν.map toProfile).weights τ * g τ) = ∑ xy, ν.weights xy * g (toProfile xy) := by
    refine (Fintype.sum_of_injective toProfile toProfile_injective _ _
      (fun τ hτ => ?_) (fun xy => ?_)).symm
    · rw [StdSimplex.weights_map, Finsupp.mapDomain_of_notMem_range _ _ hτ, zero_mul]
    · rw [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective toProfile_injective]
  rw [beliefPayoff, h]
  simp only [g, payoff0_toProfile]
  rw [Fintype.sum_prod_type, sum_S31, sum_S32, sum_S32]

/-- Weights of the correlated belief: `1/2` on `(L, L)` and on `(R, R)`. -/
noncomputable def diagWeights (xy : S3 1 × S3 2) : ℝ :=
  if xy = (L1, L2) ∨ xy = (R1, R2) then 1 / 2 else 0

/-- The correlated belief. -/
noncomputable def diag : StdSimplex ℝ (S3 1 × S3 2) :=
  StdSimplex.ofWeights diagWeights (fun xy ↦ by unfold diagWeights; split_ifs <;> norm_num)
    (by
      rw [Fintype.sum_prod_type, sum_S31, sum_S32, sum_S32]
      simp [diagWeights, L1_ne_R1, L2_ne_R2, L1_ne_R1.symm, L2_ne_R2.symm]
      norm_num)

/-- Against the correlated belief, `Mid` is a best reply among all four actions. -/
theorem mid_bestReply_correlated :
    G3.IsBestResponseToBelief 0 (diag.map toProfile) Set.univ Mid := by
  intro b _
  have hw : ∀ xy, diag.weights xy = diagWeights xy :=
    fun xy ↦ StdSimplex.ofWeights_weights _ _ _ _
  rw [beliefPayoff_map, beliefPayoff_map]
  simp only [hw, diagWeights]
  rcases S30_cases b with rfl | rfl | rfl | rfl <;>
    simp [u0, L1_ne_R1, L2_ne_R2, L1_ne_R1.symm, L2_ne_R2.symm, D_ne_U, Mid_ne_U, Mid_ne_D,
      N_ne_U, N_ne_D, N_ne_Mid] <;> norm_num

/-- Against every independent belief, some action does strictly better than `Mid`. -/
theorem mid_not_bestReply_independent (p : StdSimplex ℝ (S3 1)) (r : StdSimplex ℝ (S3 2)) :
    ¬ G3.IsBestResponseToBelief 0 ((p.prod r).map toProfile) Set.univ Mid := by
  intro h
  have hp : p.weights L1 + p.weights R1 = 1 := (sum_S31 _).symm.trans p.total_of_fintype
  have hr : r.weights L2 + r.weights R2 = 1 := (sum_S32 _).symm.trans r.total_of_fintype
  have hp0 := p.weights_nonneg L1
  have hr0 := r.weights_nonneg L2
  have hp1 := p.weights_nonneg R1
  have hr1 := r.weights_nonneg R2
  have hU := h U trivial
  have hD := h D trivial
  have hN := h N trivial
  simp only [beliefPayoff_map, StdSimplex.prod_apply] at hU hD hN
  simp [u0, L1_ne_R1, L2_ne_R2, L1_ne_R1.symm, L2_ne_R2.symm, D_ne_U, Mid_ne_U, Mid_ne_D,
      N_ne_U, N_ne_D, N_ne_Mid] at hU hD hN
  set a := p.weights L1
  set b := r.weights L2
  have ha' : p.weights R1 = 1 - a := by linarith
  have hb' : r.weights R2 = 1 - b := by linarith
  rw [ha', hb'] at hU hD hN
  rcases lt_trichotomy (a * b) ((1 - a) * (1 - b)) with hlt | heq | hgt
  · nlinarith
  · have hab : b = 1 - a := by nlinarith
    rw [hab] at hN
    nlinarith [sq_nonneg (2 * a - 1)]
  · nlinarith

/-! ### Boundaries of the hypotheses

Each example shows that a hypothesis of a library theorem cannot be dropped. -/

open Classical in
/-- One player with actions `false` and `true`: `badF X = {true}` if `false ∈ X`, and `∅`
otherwise. It is monotone but does not keep nonempty families nonempty. -/
noncomputable def badF : (∀ _ : Unit, Set Bool) →o (∀ _ : Unit, Set Bool) where
  toFun X _ := if false ∈ X () then {true} else ∅
  monotone' X Y h u := by
    by_cases hx : false ∈ X ()
    · have hy : false ∈ Y () := h () hx
      simp only [hx, hy, ↓reduceIte, le_refl]
    · simp only [hx, ↓reduceIte]
      exact Set.empty_subset _

open Classical in
theorem badF_apply (X : ∀ _ : Unit, Set Bool) (u : Unit) :
    badF X u = if false ∈ X () then {true} else ∅ := rfl

theorem badF_not_keeps_nonempty : badF (fun _ ↦ {true}) () = ∅ := by
  rw [badF_apply]
  simp

theorem deletionIter_badF_one : FiniteRationalizability.deletionIter badF 1 = fun _ ↦ {true} := by
  rw [FiniteRationalizability.deletionIter_succ_eq]
  funext u
  rw [badF_apply]
  simp

theorem deletionIter_badF_two : FiniteRationalizability.deletionIter badF 2 = fun _ ↦ ∅ := by
  rw [FiniteRationalizability.deletionIter_succ_eq, deletionIter_badF_one]
  funext u
  rw [badF_apply]
  simp

/-- For `badF` the round bound `∑ i, (|S i| - 1)` is `1`. -/
example : ∑ _u : Unit, (Fintype.card Bool - 1) = 1 := by decide

/-- Without the nonemptiness hypothesis the transition from index `1` to index `2` still deletes an
action, so `deletionIter_succ_sum_eq` needs it. -/
example :
    FiniteRationalizability.deletionIter badF 2 ≠ FiniteRationalizability.deletionIter badF 1 := by
  rw [deletionIter_badF_one, deletionIter_badF_two]
  intro h
  have := congrFun h ()
  exact Set.singleton_ne_empty true this.symm

/-- ... and the survivors at index `1` are not the greatest post-fixed point, so
`deletionIter_sum_eq_gfp` needs it too. -/
example : FiniteRationalizability.deletionIter badF 1 ≠ OrderHom.gfp badF := by
  have hfalse : false ∉ OrderHom.gfp badF () := by
    intro hf
    have h1 : false ∈ badF (OrderHom.gfp badF) () := (OrderHom.map_gfp badF).ge () hf
    rw [badF_apply] at h1
    simp [hf] at h1
  have hgfp : OrderHom.gfp badF () = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro b hb
    have h1 : b ∈ badF (OrderHom.gfp badF) () := (OrderHom.map_gfp badF).ge () hb
    rw [badF_apply] at h1
    simp only [hfalse, ↓reduceIte] at h1
    exact Set.notMem_empty b h1
  rw [deletionIter_badF_one]
  intro h
  have := congrFun h ()
  rw [hgfp] at this
  exact Set.singleton_ne_empty true this

/-- A single legal step from a family with an empty survivor set can empty another player: the
row `T` is strictly dominated vacuously, as no column survives. So `IsStrictDeletionStep.nonempty`
needs every current survivor set to be nonempty. -/
theorem step_from_empty_column :
    G.IsStrictDeletionStep (fam {T} ∅) (fam ∅ ∅) ∧ ¬ (fam ∅ ∅ 0 : Set (A 0)).Nonempty := by
  refine ⟨⟨fun i ↦ ?_, fun h ↦ ?_, fun i ↦ ?_⟩, fun ⟨_, h⟩ ↦ h⟩
  · match i with
    | 0 => exact Set.empty_subset _
    | 1 => exact le_rfl
  · have hT : T ∈ fam ∅ ∅ 0 := by rw [h]; exact rfl
    exact hT
  · match i with
    | 0 =>
      intro a ha _
      rw [show a = T from ha]
      refine ⟨StdSimplex.single T, fun b hb ↦ ?_, fun σ hσ ↦ ?_⟩
      · have : b = T := by
          by_contra hne
          exact hb (by simp [StdSimplex.weights_single, Ne.symm hne])
        exact this
      · exact absurd (hσ 1 (by decide)) (Set.notMem_empty _)
    | 1 =>
      intro a ha
      exact absurd ha (Set.notMem_empty _)

/-- Such a family is not reachable from the whole game. -/
example : ¬ Relation.ReflTransGen G.IsStrictDeletionStep ⊤ (fam {T} ∅) := fun h ↦
  (Set.not_nonempty_empty) (G.nonempty_of_reflTransGen h 1)

/-! ### Initially empty action types

With the action types `Fin 0` and `Fin 3`, no family has nonempty components, so the hypothesis
that `F` keeps families of nonempty sets nonempty holds vacuously for every operator. The monotone
operator that removes each player's least survivor still deletes at the transition from index
`N = (0 - 1) + (3 - 1) = 2` to index `3`, and already index `0` has an empty component. So the
nonemptiness and stabilization theorems need nonempty action types. -/

/-- Action types with an empty first type. -/
def E : Fin 2 → Type
  | 0 => Fin 0
  | 1 => Fin 3

instance instFintypeE : ∀ i, Fintype (E i)
  | 0 => inferInstanceAs (Fintype (Fin 0))
  | 1 => inferInstanceAs (Fintype (Fin 3))

instance instLinearOrderE : ∀ i, LinearOrder (E i)
  | 0 => inferInstanceAs (LinearOrder (Fin 0))
  | 1 => inferInstanceAs (LinearOrder (Fin 3))

/-- Keep exactly the survivors that lie above another survivor of the same player. -/
def dropMin : (∀ i, Set (E i)) →o (∀ i, Set (E i)) where
  toFun X i := {a | a ∈ X i ∧ ∃ b ∈ X i, b < a}
  monotone' _ _ h i _ ha := ⟨h i ha.1, ha.2.elim fun b hb ↦ ⟨b, h i hb.1, hb.2⟩⟩

theorem not_nonempty_E0 : ¬ Nonempty (E 0) := fun ⟨x⟩ ↦ (x : Fin 0).elim0

/-- The nonemptiness-preservation hypothesis holds vacuously. -/
theorem dropMin_keeps_nonempty :
    ∀ X : ∀ i, Set (E i), (∀ i, (X i).Nonempty) → ∀ i, (dropMin X i).Nonempty :=
  fun _ h ↦ (not_nonempty_E0 ⟨(h 0).some⟩).elim

theorem sum_card_E_sub_one : ∑ i, (Fintype.card (E i) - 1) = 2 := by decide

theorem le_val_of_mem_deletionIter_dropMin (n : ℕ) (a : Fin 3)
    (ha : (a : E 1) ∈ FiniteRationalizability.deletionIter dropMin n 1) : n ≤ a.val := by
  induction n generalizing a with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [FiniteRationalizability.deletionIter_succ_eq] at ha
    obtain ⟨-, b, hb, hba⟩ := ha
    have h1 := ih b hb
    have h2 : (b : Fin 3) < a := hba
    have h3 := Fin.lt_def.mp h2
    omega

theorem mem_deletionIter_dropMin_one (a : Fin 3) (ha : 0 < a.val) :
    (a : E 1) ∈ FiniteRationalizability.deletionIter dropMin 1 1 := by
  rw [FiniteRationalizability.deletionIter_succ_eq]
  exact ⟨Set.mem_univ _, (0 : Fin 3), Set.mem_univ _, Fin.lt_def.mpr ha⟩

theorem two_mem_deletionIter_dropMin_two :
    ((2 : Fin 3) : E 1) ∈ FiniteRationalizability.deletionIter dropMin 2 1 := by
  rw [FiniteRationalizability.deletionIter_succ_eq]
  exact ⟨mem_deletionIter_dropMin_one 2 (by decide), (1 : Fin 3),
    mem_deletionIter_dropMin_one 1 (by decide), Fin.lt_def.mpr (by decide)⟩

/-- With an empty action type the transition from index `N` to index `N + 1` still deletes an
action, although `dropMin` is monotone and keeps nonempty families nonempty (vacuously): so
`deletionIter_succ_sum_eq` needs nonempty action types. -/
theorem dropMin_transition_deletes :
    FiniteRationalizability.deletionIter dropMin ((∑ i, (Fintype.card (E i) - 1)) + 1) ≠
      FiniteRationalizability.deletionIter dropMin (∑ i, (Fintype.card (E i) - 1)) := by
  rw [sum_card_E_sub_one]
  intro h
  have h2 := two_mem_deletionIter_dropMin_two
  rw [← h] at h2
  have := le_val_of_mem_deletionIter_dropMin 3 2 h2
  omega

/-- Already the starting family has an empty component, so `deletionIter_nonempty` needs
nonempty action types too. -/
theorem dropMin_iter_zero_empty :
    ¬ (FiniteRationalizability.deletionIter dropMin 0 0).Nonempty :=
  fun ⟨x, _⟩ ↦ (x : Fin 0).elim0

/-- The constant game on the same action sets: every payoff is `0`. -/
def Gk : StrategicGame (Fin 2) A where
  payoff _ _ := 0
  strategy_nonempty i := match i with
    | 0 => ⟨T⟩
    | 1 => ⟨L⟩

/-- In the constant game every action is rationalizable. -/
theorem Gk_isSelfJustifying_top : Gk.IsSelfJustifying ⊤ := by
  intro i a _
  refine ⟨StdSimplex.single (fun j ↦ (Gk.strategy_nonempty j.1).some), fun _ _ _ ↦ trivial,
    fun b _ ↦ ?_⟩
  simp [beliefPayoff, Gk]

/-- The restriction `{T} × {L}` is terminal in the constant game. -/
theorem Gk_terminal_TL : Gk.IsStrictDeletionTerminal (fam {T} {L}) := by
  have hne : ∀ j, (fam {T} {L} j).Nonempty
    | 0 => ⟨T, rfl⟩
    | 1 => ⟨L, rfl⟩
  intro i
  match i with
  | 0 =>
    intro a ha
    rw [show a = T from ha]
    exact Gk.not_isStrictlyDominatedIn_of_eq_singleton hne rfl
  | 1 =>
    intro a ha
    rw [show a = L from ha]
    exact Gk.not_isStrictlyDominatedIn_of_eq_singleton hne rfl

/-- Terminality alone does not identify the rationalizable family: `{T} × {L}` is terminal but
misses the rationalizable row `M`. -/
theorem Gk_terminal_ne_rationalizableSet : fam {T} {L} ≠ Gk.rationalizableSet := by
  intro h
  have hM : M ∈ Gk.rationalizableSet 0 := Gk_isSelfJustifying_top.le_rationalizableSet 0 trivial
  rw [← h] at hM
  exact T_ne_M (show M = T from hM).symm

/-- Hence that terminal state is not reachable from the whole game, which is why
`eq_rationalizableSet_of_isStrictDeletionTerminal` assumes reachability. -/
example : ¬ Relation.ReflTransGen Gk.IsStrictDeletionStep ⊤ (fam {T} {L}) := fun h ↦
  Gk_terminal_ne_rationalizableSet
    (Gk.eq_rationalizableSet_of_isStrictDeletionTerminal h Gk_terminal_TL)

/-- `survivorCount` uses `Set.ncard`, which assigns `0` to an infinite set: with one player whose
actions are the natural numbers, the whole game counts `0`. -/
theorem survivorCount_univ_nat :
    FiniteRationalizability.survivorCount (S := fun _ : Unit ↦ ℕ) (fun _ ↦ Set.univ) = 0 := by
  simp [FiniteRationalizability.survivorCount, Set.Infinite.ncard Set.infinite_univ]

/-- So `card_le_survivorCount` needs finite action types: a nonempty survivor set may count `0`. -/
example : ¬ Fintype.card Unit ≤
    FiniteRationalizability.survivorCount (S := fun _ : Unit ↦ ℕ) (fun _ ↦ Set.univ) := by
  rw [survivorCount_univ_nat]
  simp

end FiniteRationalizabilityTest
