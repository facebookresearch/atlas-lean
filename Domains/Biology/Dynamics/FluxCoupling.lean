/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Flux coupling relations and the kernel test for full coupling

A metabolic network is a stoichiometric matrix `S` with `m` rows (internal
metabolites) and `n` columns (reactions) together with the set `Irr` of
irreversible reactions. Its steady-state flux cone is
`C = {v : S v = 0, v i ≥ 0 for i ∈ Irr}`. Reactions are indexed by `Fin n`
(the page writes `{1, …, n}`).

This module defines the flux cone (`fluxCone`), blocked reactions (`IsBlocked`)
and full coupling (`FullyCoupled`), together with directional coupling
(`DirectionalCoupling`), partial coupling (`PartialCoupling`) and uncoupling
witnesses (`UncouplingWitness`), and proves the kernel test for full coupling
(`fullyCoupled_iff_kernel`): when no reaction is blocked, reactions `i` and `j`
are fully coupled if and only if `v i = λ * v j` for every `v ∈ ker S` for some
nonzero `λ`.

Sources: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool
for the computation of flux coupling in genome-scale metabolic networks", BMC
Bioinformatics 13 (2012) 57, Eq. (1), Definitions 1–2 and Lemma 1,
https://doi.org/10.1186/1471-2105-13-57; A. P. Burgard, E. V. Nikolaev,
C. H. Schilling and C. D. Maranas, "Flux coupling analysis of genome-scale
metabolic network reconstructions", Genome Research 14 (2004) 301–312,
https://doi.org/10.1101/gr.1926504.
-/

@[expose] public section

namespace WantedExt.Biology.FluxCouplingWanted

/-- The steady-state flux cone `C = {v ∈ ℝⁿ : S v = 0, v_i ≥ 0 for all i ∈ Irr}` of the metabolic
network `(S, Irr)`.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Eq. (1). -/
def fluxCone {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (Irr : Finset (Fin n)) :
    Set (Fin n → ℝ) :=
  {v | S.mulVec v = 0 ∧ ∀ i ∈ Irr, 0 ≤ v i}

/-- Reaction `i` is blocked if `v_i = 0` for every `v` in the flux cone `C` (`fluxCone S Irr`).

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Definition 1. -/
def IsBlocked {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (Irr : Finset (Fin n))
    (i : Fin n) : Prop :=
  ∀ v ∈ fluxCone S Irr, v i = 0

/-- Full coupling `i ∽ j`: there is `λ ≠ 0` with `v_j = λ v_i` for every `v` in the flux cone `C`.
The source defines it for unblocked reactions `i` and `j`; here it is defined for every pair.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Definition 2. -/
def FullyCoupled {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (i j : Fin n) : Prop :=
  ∃ lam : ℝ, lam ≠ 0 ∧ ∀ v ∈ fluxCone S Irr, v j = lam * v i

/-- Directional coupling `i →⁼⁰ j`: `v_i = 0` implies `v_j = 0` for every `v` in the flux cone `C`.
The source defines it for unblocked reactions `i` and `j`; here it is defined for every pair.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Definition 2. -/
def DirectionalCoupling {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (i j : Fin n) : Prop :=
  ∀ v ∈ fluxCone S Irr, v i = 0 → v j = 0

/-- Partial coupling `i ↔⁼⁰ j`: `v_i = 0` if and only if `v_j = 0`, for every `v` in the flux cone
`C`. The source defines it for unblocked reactions `i` and `j`; here it is defined for every pair.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Definition 2. -/
def PartialCoupling {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (i j : Fin n) : Prop :=
  ∀ v ∈ fluxCone S Irr, (v i = 0 ↔ v j = 0)

/-- Uncoupling witness `i ↦ j`: some `v` in the flux cone `C` has `v_i = 0` and `v_j ≠ 0`. The
source defines it for unblocked reactions `i` and `j`; here it is defined for every pair.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Definition 2. -/
def UncouplingWitness {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (i j : Fin n) : Prop :=
  ∃ v ∈ fluxCone S Irr, v i = 0 ∧ v j ≠ 0

private theorem mem_fluxCone (m n : ℕ) (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (v : Fin n → ℝ) :
    v ∈ fluxCone S Irr ↔ S.mulVec v = 0 ∧ ∀ i ∈ Irr, 0 ≤ v i :=
  Iff.rfl

private theorem mem_ker_mulVec (m n : ℕ) (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    v ∈ LinearMap.ker S.mulVecLin ↔ S.mulVec v = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]

private theorem mem_ker_of_mem_fluxCone (m n : ℕ) (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (v : Fin n → ℝ) (hv : v ∈ fluxCone S Irr) :
    v ∈ LinearMap.ker S.mulVecLin :=
  (mem_ker_mulVec m n S v).mpr ((mem_fluxCone m n S Irr v).mp hv).1

private theorem exists_pos_of_not_blocked (m n : ℕ) (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (k : Fin n) (hk : k ∈ Irr) (h : ¬IsBlocked S Irr k) :
    ∃ w ∈ fluxCone S Irr, 0 < w k := by
  by_contra hcon
  apply h
  intro v hv
  by_contra hne
  apply hcon
  refine ⟨v, hv, ?_⟩
  have hge : 0 ≤ v k := ((mem_fluxCone m n S Irr v).mp hv).2 k hk
  exact lt_of_le_of_ne hge (Ne.symm hne)

private theorem exists_interior (m n : ℕ) (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (h : ∀ k, ¬IsBlocked S Irr k) :
    ∃ W ∈ fluxCone S Irr, ∀ l ∈ Irr, 0 < W l := by
  classical
  have hall : ∀ k : Fin n, ∃ w : Fin n → ℝ,
      k ∈ Irr → w ∈ fluxCone S Irr ∧ 0 < w k := by
    intro k
    by_cases hk : k ∈ Irr
    · obtain ⟨w, hwC, hwpos⟩ := exists_pos_of_not_blocked m n S Irr k hk (h k)
      exact ⟨w, fun _ => ⟨hwC, hwpos⟩⟩
    · exact ⟨0, fun hmem => absurd hmem hk⟩
  choose w hw using hall
  refine ⟨(∑ k ∈ Irr, w k), ?_, ?_⟩
  · rw [mem_fluxCone]
    refine ⟨?_, ?_⟩
    · rw [← Matrix.mulVecLin_apply, map_sum]
      apply Finset.sum_eq_zero
      intro k hk
      rw [Matrix.mulVecLin_apply]
      exact ((mem_fluxCone m n S Irr (w k)).mp (hw k hk).1).1
    · intro l hl
      rw [Finset.sum_apply]
      apply Finset.sum_nonneg
      intro k hk
      exact ((mem_fluxCone m n S Irr (w k)).mp (hw k hk).1).2 l hl
  · intro l hl
    rw [Finset.sum_apply]
    apply Finset.sum_pos'
    · intro k hk
      exact ((mem_fluxCone m n S Irr (w k)).mp (hw k hk).1).2 l hl
    · exact ⟨l, hl, (hw l hl).2⟩

private theorem cone_relation_extend (m n : ℕ) (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (i j : Fin n) (lam : ℝ) (h : ∀ k, ¬IsBlocked S Irr k)
    (hlam : ∀ v ∈ fluxCone S Irr, v j = lam * v i) (v : Fin n → ℝ)
    (hv : v ∈ LinearMap.ker S.mulVecLin) : v j = lam * v i := by
  classical
  obtain ⟨W, hWC, hWpos⟩ := exists_interior m n S Irr h
  have hWnn : ∀ l ∈ Irr, 0 ≤ W l := fun l hl => le_of_lt (hWpos l hl)
  have hWne : ∀ l ∈ Irr, W l ≠ 0 := fun l hl => ne_of_gt (hWpos l hl)
  have hfnn : ∀ l ∈ Irr, 0 ≤ |v l| / W l :=
    fun l hl => div_nonneg (abs_nonneg _) (hWnn l hl)
  set t : ℝ := (∑ l ∈ Irr, |v l| / W l) + 1 with ht
  have ht_lb : ∀ l ∈ Irr, |v l| / W l ≤ t := by
    intro l hl
    rw [ht]
    exact (Finset.single_le_sum (fun k hk => hfnn k hk) hl).trans
      (le_add_of_nonneg_right zero_le_one)
  have ht_nn : 0 ≤ t := by
    rw [ht]
    exact add_nonneg (Finset.sum_nonneg (fun l hl => hfnn l hl)) zero_le_one
  have hSW : S.mulVec W = 0 := ((mem_fluxCone m n S Irr W).mp hWC).1
  have e1 : S.mulVecLin v = 0 := LinearMap.mem_ker.mp hv
  have e2 : S.mulVecLin W = 0 := by
    rw [Matrix.mulVecLin_apply]
    exact hSW
  have hmul_add : S.mulVec (v + t • W) = 0 := by
    rw [← Matrix.mulVecLin_apply, map_add, map_smul, e1, e2, smul_zero, add_zero]
  have hmul_smul : S.mulVec (t • W) = 0 := by
    rw [← Matrix.mulVecLin_apply, map_smul, e2, smul_zero]
  have huC : v + t • W ∈ fluxCone S Irr := by
    rw [mem_fluxCone]
    refine ⟨hmul_add, ?_⟩
    intro l hl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hle : |v l| ≤ t * W l := by
      have hmul := mul_le_mul_of_nonneg_right (ht_lb l hl) (hWnn l hl)
      rwa [div_mul_cancel₀ _ (hWne l hl)] at hmul
    have habs : -v l ≤ |v l| := neg_le_abs _
    linarith
  have htWC : t • W ∈ fluxCone S Irr := by
    rw [mem_fluxCone]
    refine ⟨hmul_smul, ?_⟩
    intro l hl
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg ht_nn (hWnn l hl)
  have h1 := hlam _ huC
  have h2 := hlam _ htWC
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  linear_combination h1 - h2

/-- **Kernel test for full coupling.** If no reaction of `(S, Irr)` is blocked,
then reactions `i` and `j` are fully coupled if and only if there is a nonzero
`λ` with `v i = λ * v j` for every `v ∈ ker S` (formalized as
`LinearMap.ker S.mulVecLin`).

Sources: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool
for the computation of flux coupling in genome-scale metabolic networks", BMC
Bioinformatics 13 (2012) 57, Eq. (1), Definitions 1–2 and Lemma 1,
https://doi.org/10.1186/1471-2105-13-57; A. P. Burgard, E. V. Nikolaev,
C. H. Schilling and C. D. Maranas, "Flux coupling analysis of genome-scale
metabolic network reconstructions", Genome Research 14 (2004) 301–312,
https://doi.org/10.1101/gr.1926504. -/
public theorem fullyCoupled_iff_kernel (m n : ℕ)
    (S : Matrix (Fin m) (Fin n) ℝ) (Irr : Finset (Fin n)) (i j : Fin n)
    (h : ∀ k, ¬IsBlocked S Irr k) :
    FullyCoupled S Irr i j ↔
      ∃ lam : ℝ, lam ≠ 0 ∧ ∀ v ∈ LinearMap.ker S.mulVecLin, v i = lam * v j := by
  constructor
  · rintro ⟨lam, hlam0, hlam⟩
    refine ⟨lam⁻¹, inv_ne_zero hlam0, ?_⟩
    intro v hv
    exact (eq_inv_mul_iff_mul_eq₀ hlam0).mpr
      (cone_relation_extend m n S Irr i j lam h hlam v hv).symm
  · rintro ⟨lam, hlam0, hlam⟩
    refine ⟨lam⁻¹, inv_ne_zero hlam0, ?_⟩
    intro v hv
    exact (eq_inv_mul_iff_mul_eq₀ hlam0).mpr
      (hlam v (mem_ker_of_mem_fluxCone m n S Irr v hv)).symm

end WantedExt.Biology.FluxCouplingWanted
