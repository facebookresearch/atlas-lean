/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DolloReduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the Dollo(k) reduction to perfect phylogeny

* `A₁` (three cells, mutations `a, b`): rows `10`, `11`, `01`. Its two columns conflict, so it
  has no perfect phylogeny, but an explicit Dollo(1) tree (`b⁺ → a⁺ → b⁻`) explains it, and so
  does the extended-matrix route of Proposition 1.
* `A₂` (four cells, four mutations): rows `0011`, `0101`, `1010`, `1100`. Every completion of
  its extended matrix that meets Proposition 1's constraints has a conflicting pair of columns,
  so it has no Dollo(1) phylogeny.
* The ILP: explicit conflict indicators, an explicit log-likelihood, and a non-binary inferred
  genotype for which the linear formula fails.
-/

@[expose] public section

open Domains.Biology.CancerGenomics.DolloReduction
open Cslib.Bioinformatics.Phylogenetics

namespace DomainsTest.Biology.CancerGenomics.DolloReduction

/-! ### A Dollo(1) matrix with no perfect phylogeny -/

/-- Rows `10`, `11`, `01` over the mutations `a = 0`, `b = 1`. -/
def A₁ : Fin 3 → Fin 2 → Bool := ![![true, false], ![true, true], ![false, true]]

/-- Its two columns show `(1,0)`, `(1,1)` and `(0,1)`. -/
theorem conflict_A₁ : Conflict A₁ 0 1 := by decide

theorem not_hasPerfectPhylogeny_A₁ : ¬ HasPerfectPhylogeny A₁ := by
  rw [hasPerfectPhylogeny_iff_forall_not_conflict]
  exact fun h => h 0 1 conflict_A₁

/-- Ancestors of the nodes: `0` root, `1 = b⁺`, `2 = a⁺`, `3 = b⁻`, and the leaves `4, 5, 6` of
the three cells. -/
def ancs : Fin 7 → List (Fin 7) :=
  ![[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 1, 2, 3, 4], [0, 1, 2, 5], [0, 1, 6]]

/-- The rooted tree `0 — 1 — 2 — 3 — 4`, `2 — 5`, `1 — 6`. -/
def tree₁ : RootedTree (Fin 7) where
  anc u v := u ∈ ancs v
  root := 0
  anc_refl := by decide
  anc_trans := by decide
  anc_antisymm := by decide
  root_anc := by decide
  anc_total := by decide

instance : DecidableRel tree₁.anc := fun u v => inferInstanceAs (Decidable (u ∈ ancs v))

/-- Non-vacuity of `DolloPhylogeny`: `b` is gained at `1`, `a` at `2`, and `b` is lost at `3`,
above the first cell. -/
def dollo₁ : DolloPhylogeny 1 (Fin 3) (Fin 2) (Fin 7) where
  toRootedTree := tree₁
  leaf := ![4, 5, 6]
  gain := ![2, 1]
  loss := ![fun _ => none, fun _ => some 3]
  eq_of_anc_leaf := by decide
  gain_ne_root := by decide
  gain_anc_loss := by decide
  not_anc_loss := by decide

instance : DecidableRel dollo₁.anc := fun u v => inferInstanceAs (Decidable (u ∈ ancs v))

theorem dollo₁_explains : dollo₁.Explains A₁ := by
  unfold DolloPhylogeny.Explains DolloPhylogeny.Carries
  decide

theorem hasDolloPhylogeny_one_A₁ : HasDolloPhylogeny 1 A₁ :=
  ⟨Fin 7, inferInstance, dollo₁, dollo₁_explains⟩

/-- `A₁` with every entry known. -/
def M₁ : Fin 3 → Fin 2 → Option Bool := fun c m => some (A₁ c m)

/-- The extended matrix keeps `1` entries as `(1, 0)` and makes `0` entries missing. -/
example : extendedMatrix 1 M₁ 1 (0, none) = some true ∧ extendedMatrix 1 M₁ 1 (0, some 0) =
    some false ∧ extendedMatrix 1 M₁ 0 (1, none) = none ∧ extendedMatrix 1 M₁ 0 (1, some 0) =
    none := by decide

/-- A completion of the extended matrix: gain columns `a⁺ = {c₁, c₂}`, `b⁺ = {c₁, c₂, c₃}`, loss
columns `a⁻ = ∅`, `b⁻ = {c₁}`. -/
def E₁ : Fin 3 → Fin 2 × Option (Fin 1) → Bool := fun c p =>
  if p.2.isNone then ![![true, true], ![true, true], ![false, true]] c p.1
  else ![![false, true], ![false, false], ![false, false]] c p.1

theorem isCompletion_E₁ : IsCompletion (extendedMatrix 1 M₁) E₁ := by
  unfold IsCompletion
  decide

theorem hasPerfectPhylogeny_E₁ : HasPerfectPhylogeny E₁ :=
  (hasPerfectPhylogeny_iff_forall_not_conflict E₁).2 (by decide)

theorem inferredGenotype_E₁ (c : Fin 3) (m : Fin 2) :
    inferredGenotype E₁ c m = (A₁ c m).toNat := by
  fin_cases c <;> fin_cases m <;> rfl

/-- Proposition 1, right to left: the extended completion `E₁` yields a completion of `M₁` with a
Dollo(1) phylogeny. -/
theorem exists_completion_M₁ : ∃ A, IsCompletion M₁ A ∧ HasDolloPhylogeny 1 A :=
  (exists_completion_hasDolloPhylogeny_iff 1 M₁).2 ⟨E₁, isCompletion_E₁, hasPerfectPhylogeny_E₁,
    fun c m => ⟨fun b hb => by
      rw [inferredGenotype_E₁, show A₁ c m = b from Option.some.inj hb], fun h => by
        cases h⟩⟩

/-- The only completion of a complete matrix is itself. -/
theorem hasDolloPhylogeny_one_A₁' : HasDolloPhylogeny 1 A₁ := by
  obtain ⟨A, hA, hD⟩ := exists_completion_M₁
  have : A = A₁ := funext fun c => funext fun m => hA c m (A₁ c m) rfl
  exact this ▸ hD

/-- With an all-zero root taxon the conflict of `A₁` is a four-gamete violation. -/
example : Splits.FourGametes (withRoot A₁ · 0) (withRoot A₁ · 1) :=
  (fourGametes_withRoot_iff_conflict A₁ 0 1).2 conflict_A₁

/-- `E₁` has an unrooted perfect phylogeny once the root taxon is added. -/
example : ∃ T, Splits.IsPerfectPhylogeny T (withRoot E₁) :=
  (hasPerfectPhylogeny_iff_exists_isPerfectPhylogeny_withRoot E₁).1 hasPerfectPhylogeny_E₁

/-! ### A matrix with no Dollo(1) phylogeny -/

/-- Rows `0011`, `0101`, `1010`, `1100` over the mutations `a, b, c, d`. -/
def A₂ : Fin 4 → Fin 4 → Bool :=
  ![![false, false, true, true], ![false, true, false, true], ![true, false, true, false],
    ![true, true, false, false]]

/-- The candidate extended completions: a `1` entry of `A₂` becomes `(1, 0)` and a `0` entry
becomes `(x, x)`, with `x` read from `X`. -/
def ext₂ (X : Fin 4 → Fin 4 → Bool) : Fin 4 → Fin 4 × Option (Fin 1) → Bool := fun c p =>
  if A₂ c p.1 then p.2.isNone else X c p.1

/-- The eight free choices `x` at the zero entries of `A₂`. -/
def X₈ (a₁ a₂ b₁ b₃ c₂ c₄ d₃ d₄ : Bool) : Fin 4 → Fin 4 → Bool :=
  ![![a₁, b₁, false, false], ![a₂, false, c₂, false], ![false, b₃, false, d₃],
    ![false, false, c₄, d₄]]

/-- Each of the `2⁸` candidates has a conflicting pair of extended columns. -/
theorem conflict_ext₂ : ∀ a₁ a₂ b₁ b₃ c₂ c₄ d₃ d₄ : Bool,
    ∃ p q, Conflict (ext₂ (X₈ a₁ a₂ b₁ b₃ c₂ c₄ d₃ d₄)) p q := by
  decide

/-- `A₂` has no Dollo(1) phylogeny, by Proposition 1, left to right. -/
theorem not_hasDolloPhylogeny_one_A₂ : ¬ HasDolloPhylogeny 1 A₂ := by
  intro h
  obtain ⟨E, hE, hPP, hF⟩ := (exists_completion_hasDolloPhylogeny_iff 1
    (fun c m => some (A₂ c m))).1 ⟨A₂, fun _ _ _ hb => Option.some.inj hb, h⟩
  have hNC := (hasPerfectPhylogeny_iff_forall_not_conflict E).1 hPP
  have hpos : ∀ c m o, A₂ c m = true → E c (m, o) = o.isNone := fun c m o hA =>
    hE c (m, o) o.isNone (by simp [extendedMatrix, hA])
  have hzero : ∀ c m, A₂ c m = false → E c (m, none) = E c (m, some 0) := by
    intro c m hA
    have := (hF c m).1 false (by rw [hA])
    unfold inferredGenotype at this
    rw [Fin.sum_univ_one] at this
    cases h₁ : E c (m, none) <;> cases h₂ : E c (m, some 0) <;> rw [h₁, h₂] at this <;>
      simp at this ⊢
  have key : E = ext₂ (X₈ (E 0 (0, some 0)) (E 1 (0, some 0)) (E 0 (1, some 0))
      (E 2 (1, some 0)) (E 1 (2, some 0)) (E 3 (2, some 0)) (E 2 (3, some 0))
      (E 3 (3, some 0))) := by
    funext c p
    obtain ⟨m, o⟩ := p
    unfold ext₂
    by_cases hA : A₂ c m = true
    · simp only [hA, ↓reduceIte]
      exact hpos c m o hA
    · simp only [hA]
      have hA' : A₂ c m = false := by simpa using hA
      have h0 : E c (m, o) = E c (m, some 0) := by
        cases o with
        | none => exact hzero c m hA'
        | some l => rw [Subsingleton.elim l 0]
      rw [h0]
      fin_cases c <;> fin_cases m <;> first | rfl | exact (hA rfl).elim
  obtain ⟨p, q, hpq⟩ := conflict_ext₂ (E 0 (0, some 0)) (E 1 (0, some 0)) (E 0 (1, some 0))
    (E 2 (1, some 0)) (E 1 (2, some 0)) (E 3 (2, some 0)) (E 2 (3, some 0)) (E 3 (3, some 0))
  rw [← key] at hpq
  exact hNC p q hpq

/-! ### The maximum-likelihood ILP -/

/-- Conflict indicators exist for the conflict-free `E₁`. -/
example : ∃ B, ConflictIndicators E₁ B :=
  (exists_conflictIndicators_iff_forall_not_conflict E₁).2 (by decide)

/-- No indicators satisfy Eqs. (7)–(10) for the conflicting `A₁`. -/
example : ¬ ∃ B, ConflictIndicators A₁ B := by
  rw [exists_conflictIndicators_iff_forall_not_conflict]
  exact fun h => h 0 1 conflict_A₁

/-- Two cells observed with mutation `0`; `E₃` gives the first the genotype `1` and the second a
gain followed by a loss, genotype `0`. -/
def I₃ : Fin 2 → Fin 1 → Option Bool := fun _ _ => some true

/-- The extended matrix: both cells gain the mutation, the second also loses it. -/
def E₃ : Fin 2 → Fin 1 × Option (Fin 1) → Bool := fun c p => p.2.isNone || c = 1

theorem inferredGenotype_E₃ : inferredGenotype E₃ 0 0 = 1 ∧ inferredGenotype E₃ 1 0 = 0 := by
  decide

/-- A true positive and a false negative: `log (1 - α) + log β`. -/
theorem logLikelihood_E₃ (α β : ℝ) :
    logLikelihood α β I₃ E₃ = Real.log (1 - α) + Real.log β := by
  simp [logLikelihood, I₃, Fin.sum_univ_two, inferredGenotype_E₃.1, inferredGenotype_E₃.2,
    emission]

/-- The linear form of `logLikelihood_eq_linear` gives the same value. -/
example (α β : ℝ) : logLikelihood α β I₃ E₃ =
    (Real.log β + (Real.log (1 - α) - Real.log β) * 1) +
      (Real.log β + (Real.log (1 - α) - Real.log β) * 0) := by
  rw [logLikelihood_eq_linear α β I₃ E₃ (by decide)]
  simp [I₃, Fin.sum_univ_two, inferredGenotype_E₃.1, inferredGenotype_E₃.2]

/-- The linear formula needs a binary genotype: at `F = -1` (a gain and two losses) with
`α = 1/2`, `β = 1/4`, `log w = log 0 = 0` but the linear expression is `-3 log 2`. -/
example : Real.log (emission (1 / 2) (1 / 4) true (-1)) ≠
    Real.log (1 / 4) + (Real.log (1 - 1 / 2) - Real.log (1 / 4)) * (-1) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4 : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h12 : Real.log (1 - 1 / 2) = -Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
  have h0 : emission (1 / 2) (1 / 4) true (-1) = 0 := by norm_num [emission]
  rw [h0, Real.log_zero, h4, h12]
  intro h
  linarith

/-- With `F = -1` the observation term is not of the binary form: the hypothesis of
`logLikelihood_eq_linear` fails. -/
example : inferredGenotype (fun (_ : Fin 1) (_ : Fin 1 × Option (Fin 2)) => true) 0 0 = -1 := by
  decide

end DomainsTest.Biology.CancerGenomics.DolloReduction
