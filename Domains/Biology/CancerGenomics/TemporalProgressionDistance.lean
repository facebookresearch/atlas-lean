/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Multiset.Sort
public import MathlibExt.LinearAlgebra.Matrix.DeflatedNeumannSeries
public import MathlibExt.LinearAlgebra.Matrix.SymmetricNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Temporal progression distance from accumulated random walks

A cohort of `N` tumor samples, indexed by a finite type `ι` with `N = card ι`, has expression
profiles `T_x ∈ ℝ^m` (`m` genes, Euclidean norm) and ordinal stages or grades `G_x ∈ ℕ`. Sun,
Zhang and Nie (2021) order the samples along a latent temporal progression as follows.

1. *Stage-weighted, locally scaled Gaussian kernel* (Eqs. (1)–(2)):
   `S(x, y) = exp(-γ_{xy} ‖T_x - T_y‖²)`, `γ_{xy} = ω_{xy} / (ε_x² + ε_y²)`,
   `ω_{xy} = 1 + |G_x - G_y|`, where `ε_x` is the distance from `T_x` to its `κ`-th nearest
   neighbour among the other profiles.
2. *Density normalization* (Eqs. (3)–(4)): `D(x) = ∑_y S(x, y)` and
   `H_{xy} = S(x, y) / (D(x) D(y))`.
3. *Symmetric transition matrix* (Eqs. (5)–(6)): `E(x) = ∑_y H_{xy}` and
   `P_{xy} = E(x)^{-1/2} H_{xy} E(y)^{-1/2}`.
4. *Accumulated transitions* (Eq. (7)): with `ψ₀` the unit eigenvector of `P` for the eigenvalue
   `1` and `P̃ = P - ψ₀ ψ₀ᵀ`, `Q = ∑_{t ≥ 1} P̃^t = (I - P̃)^† - I`.
5. *Temporal progression distance* (Eqs. (8)–(9)): `TPD(x, y) = ‖Q(x, ·) - Q(y, ·)‖₂`, the
   progression score `s(x) = TPD(x₀, x)`, and the root `x₀`, a lowest-stage sample farthest in
   TPD from a reference sample `x_ref` of maximal stage.

## Main definitions

* `knnDistance T κ x`: the distance from `T x` to its `κ`-th nearest neighbour.
* `TumorCohort`: profiles, stages and the neighbour rank `κ`.
* `TumorCohort.similarity`, `density`, `anisotropicKernel`, `rowNormalization`,
  `transitionMatrix`, `stationaryVector`, `deflatedTransitionMatrix`, `accumulatedTransitions`,
  `tpd`, `progressionScore`, `IsProgressionRoot`: the objects of Eqs. (1)–(9).

## Main results

* `TumorCohort.transitionMatrix_pos`, `TumorCohort.isSymm_transitionMatrix`: `P` is symmetric with
  positive entries.
* `TumorCohort.stationaryVector_dotProduct_self`,
  `TumorCohort.transitionMatrix_mulVec_stationaryVector`: `ψ₀ = E^{1/2} / ‖E^{1/2}‖₂` is a unit
  eigenvector of `P` for the eigenvalue `1`.
* `TumorCohort.isSimpleDominantUnitEigenvector`: the eigenvalue `1` of `P` is simple, with
  eigenvector `ψ₀`, and every other real eigenvalue lies in `(-1, 1)`; so `P̃` does not depend on
  the sign of `ψ₀` (`TumorCohort.deflation_eq_deflatedTransitionMatrix`).
* `TumorCohort.abs_lt_one_of_mulVec_deflatedTransitionMatrix`,
  `TumorCohort.spectralRadius_deflatedTransitionMatrix_lt_one`: every eigenvalue of `P̃` lies in
  `(-1, 1)`, so its spectral radius is `< 1`.
* `TumorCohort.isUnit_det_one_sub_deflatedTransitionMatrix`,
  `TumorCohort.hasSum_accumulatedTransitions`, `TumorCohort.accumulatedTransitions_eq`,
  `TumorCohort.accumulatedTransitions_eq_of_mul_mul_eq`:
  `I - P̃` is invertible, the series `∑_{t ≥ 1} P̃^t` converges, and its sum is
  `(I - P̃)⁻¹ - I`, which is also `X - I` for every generalized inverse `X` of `I - P̃` (the
  Moore–Penrose inverse included).
* `TumorCohort.exists_spectral_accumulatedTransitions`: along any orthonormal eigenbasis
  `(λ_k, ψ_k)` of `P`, `Q = ∑_{k ≥ 1} (λ_k / (1 - λ_k)) ψ_k ψ_kᵀ`, and
  `TPD(x, y)² = ∑_{k ≥ 1} (λ_k / (1 - λ_k))² (ψ_k(x) - ψ_k(y))²`: TPD is the Euclidean distance in
  a diffusion-map embedding summed over all time scales.
* `TumorCohort.tpd_self`, `TumorCohort.tpd_comm`, `TumorCohort.tpd_triangle`: TPD is a
  pseudometric.
* `TumorCohort.exists_isProgressionRoot`: a root exists for every reference sample of maximal
  stage.

## Conventions

The construction is meant for `N ≥ 1`, `1 ≤ κ ≤ N - 1` and every `ε_x > 0`, which makes each
`γ_{xy}` finite; `TumorCohort.localScale_pos` shows that pairwise distinct profiles give
`ε_x > 0`. All spectral results below hold for every cohort: `S(x, y) > 0` holds for every real
`γ_{xy}`, and with Lean's convention `t / 0 = 0` a cohort with `ε_x = ε_y = 0` has `γ_{xy} = 0` and
`S(x, y) = 1`. `knnDistance` is `0` when `κ ≥ N`, and `κ = 0` gives the value for `κ = 1`. The
unit vector `ψ₀` needs `N ≥ 1`.
The paper writes the Moore–Penrose inverse `(I - P̃)^†`; since `I - P̃` is invertible, it is the
inverse `(I - P̃)⁻¹`. The choice of `x_ref` among maximal-stage samples is left free, as in the
paper, where it is random.

## References

* X. Sun, J. Zhang, Q. Nie, *Inferring latent temporal progression and regulatory networks from
  cross-sectional transcriptomic data of cancer samples*, PLoS Computational Biology 17(3)
  (2021), e1008379, Methods, "Temporal progression inference for cancer samples", Eqs. (1)–(9).
  DOI 10.1371/journal.pcbi.1008379, PMCID PMC7968745.
-/

@[expose] public section

open Finset Matrix

namespace Domains.Biology.CancerGenomics.TemporalProgressionDistance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Nearest-neighbour distances -/

/-- **The `κ`-th nearest-neighbour distance.** For points `T : ι → E` of a metric space and
`x : ι`, the `κ`-th smallest of the `N - 1` distances `dist (T x) (T y)`, `y ≠ x`, counted with
multiplicity (`κ = 1` is the nearest neighbour). It is `0` when `κ ≥ N`; with natural-number
subtraction, `κ = 0` gives the same value as `κ = 1`.

Source: X. Sun, J. Zhang, Q. Nie, PLoS Comput. Biol. 17(3) (2021), e1008379, Methods, text after
Eq. (2); PMCID PMC7968745. -/
noncomputable def knnDistance {E : Type*} [PseudoMetricSpace E] (T : ι → E) (κ : ℕ) (x : ι) :
    ℝ :=
  (((univ.erase x).val.map fun y => dist (T x) (T y)).sort).getD (κ - 1) 0

/-- For pairwise distinct points and `1 ≤ κ ≤ N - 1`, the `κ`-th nearest-neighbour distance is
positive. -/
theorem knnDistance_pos {E : Type*} [PseudoMetricSpace E] {T : ι → E}
    (hT : ∀ x y, x ≠ y → 0 < dist (T x) (T y)) {κ : ℕ} (hκ : 1 ≤ κ)
    (hκN : κ < Fintype.card ι) (x : ι) : 0 < knnDistance T κ x := by
  set l := ((univ.erase x).val.map fun y => dist (T x) (T y)).sort with hl
  have hlen : κ - 1 < l.length := by
    rw [hl, Multiset.length_sort, Multiset.card_map, card_val, card_erase_of_mem (mem_univ x),
      card_univ]
    omega
  rw [knnDistance, ← hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
    Option.getD_some]
  have hmem : l[κ - 1] ∈ (univ.erase x).val.map fun y => dist (T x) (T y) :=
    (Multiset.mem_sort _).1 (List.getElem_mem hlen)
  obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.1 hmem
  rw [← hxy]
  exact hT x y (Ne.symm (ne_of_mem_erase hy))

/-! ### The model -/

/-- **A cohort of tumor samples.** Samples are indexed by a finite type `ι` (`N = card ι`); each
has an expression profile `T_x ∈ ℝ^m` with the Euclidean norm and an ordinal stage or grade
`G_x`. The neighbour rank `κ` sets the local scale `ε_x` as the distance to the `κ`-th nearest
neighbour; the construction is meant for `1 ≤ κ ≤ N - 1`.

Source: X. Sun, J. Zhang, Q. Nie, PLoS Comput. Biol. 17(3) (2021), e1008379, Methods,
Eqs. (1)–(2); PMCID PMC7968745. -/
structure TumorCohort (ι : Type*) (m : ℕ) where
  /-- The expression profile `T_x ∈ ℝ^m` of each sample. -/
  profile : ι → EuclideanSpace ℝ (Fin m)
  /-- The ordinal stage or grade `G_x` of each sample. -/
  stage : ι → ℕ
  /-- The neighbour rank `κ` of the local scale. -/
  neighbourRank : ℕ

namespace TumorCohort

variable {m : ℕ} (C : TumorCohort ι m)

/-- **Local scale.** `ε_x`, the Euclidean distance from `T_x` to its `κ`-th nearest neighbour
among the other profiles.

Source: X. Sun, J. Zhang, Q. Nie, PLoS Comput. Biol. 17(3) (2021), e1008379, Methods, text after
Eq. (2); PMCID PMC7968745. -/
noncomputable def localScale (x : ι) : ℝ :=
  knnDistance C.profile C.neighbourRank x

/-- **Stage weight.** `ω_{xy} = 1 + |G_x - G_y|`.

Source: X. Sun, J. Zhang, Q. Nie, PLoS Comput. Biol. 17(3) (2021), e1008379, Methods, text after
Eq. (2); PMCID PMC7968745. -/
def stageWeight (x y : ι) : ℝ :=
  1 + |(C.stage x : ℝ) - C.stage y|

/-- **Kernel bandwidth.** `γ_{xy} = ω_{xy} / (ε_x² + ε_y²)`; it is `0` when `ε_x = ε_y = 0`.

Source: X. Sun, J. Zhang, Q. Nie, PLoS Comput. Biol. 17(3) (2021), e1008379, Methods, Eq. (2);
PMCID PMC7968745. -/
noncomputable def bandwidth (x y : ι) : ℝ :=
  C.stageWeight x y / (C.localScale x ^ 2 + C.localScale y ^ 2)

/-- **Stage-weighted, locally scaled Gaussian kernel.**
`S(x, y) = exp(-γ_{xy} ‖T_x - T_y‖²)` with `γ_{xy} = (1 + |G_x - G_y|) / (ε_x² + ε_y²)`.

Source: X. Sun, J. Zhang, Q. Nie, PLoS Comput. Biol. 17(3) (2021), e1008379, Methods, Eq. (1);
PMCID PMC7968745. -/
noncomputable def similarity : Matrix ι ι ℝ :=
  of fun x y => Real.exp (-(C.bandwidth x y * ‖C.profile x - C.profile y‖ ^ 2))

/-- **Sampling-density proxy.** `D(x) = ∑_y S(x, y)`.

Source: X. Sun, J. Zhang, Q. Nie, PLoS Comput. Biol. 17(3) (2021), e1008379, Methods, Eq. (4);
PMCID PMC7968745. -/
noncomputable def density (x : ι) : ℝ :=
  ∑ y, C.similarity x y

/-- **Anisotropic kernel.** `H_{xy} = S(x, y) / (D(x) D(y))`.

Source: X. Sun, J. Zhang, Q. Nie, PLoS Comput. Biol. 17(3) (2021), e1008379, Methods, Eq. (3);
PMCID PMC7968745. -/
noncomputable def anisotropicKernel : Matrix ι ι ℝ :=
  of fun x y => C.similarity x y / (C.density x * C.density y)

/-- **Row normalization of `H`.** `E(x) = ∑_y H_{xy}`.

Source: X. Sun, J. Zhang, Q. Nie, PLoS Comput. Biol. 17(3) (2021), e1008379, Methods, Eq. (6);
PMCID PMC7968745. -/
noncomputable def rowNormalization (x : ι) : ℝ :=
  ∑ y, C.anisotropicKernel x y

/-- **Symmetric transition matrix.** `P_{xy} = E(x)^{-1/2} H_{xy} E(y)^{-1/2}`, the symmetric
normalization of `H` by its row sums `E` (`transitionMatrix_apply`).

Source: X. Sun, J. Zhang, Q. Nie, PLoS Comput. Biol. 17(3) (2021), e1008379, Methods, Eq. (5);
PMCID PMC7968745. -/
noncomputable def transitionMatrix : Matrix ι ι ℝ :=
  symmetricNormalization C.anisotropicKernel

/-- **Stationary vector.** `ψ₀ = E^{1/2} / ‖E^{1/2}‖₂`, with coordinates
`ψ₀(x) = √(E(x)) / √(∑_y E(y))` (`stationaryVector_apply`). The source takes `ψ₀` to be the
eigenvector of `P` for the eigenvalue `1`; this is that eigenvector in explicit unit form
(`stationaryVector_dotProduct_self`, `transitionMatrix_mulVec_stationaryVector`), unique up to sign
(`isSimpleDominantUnitEigenvector`, `deflation_eq_deflatedTransitionMatrix`).

Source: X. Sun, J. Zhang, Q. Nie, PLoS Comput. Biol. 17(3) (2021), e1008379, Methods, text after
Eq. (7); PMCID PMC7968745. -/
noncomputable def stationaryVector : ι → ℝ :=
  sqrtRowSumUnit C.anisotropicKernel

/-- **Deflated transition matrix.** `P̃ = P - ψ₀ ψ₀ᵀ`.

Source: X. Sun, J. Zhang, Q. Nie, PLoS Comput. Biol. 17(3) (2021), e1008379, Methods, text after
Eq. (7); PMCID PMC7968745. -/
noncomputable def deflatedTransitionMatrix : Matrix ι ι ℝ :=
  deflation C.transitionMatrix C.stationaryVector

/-- **Accumulated transitions.** `Q = ∑_{t ≥ 1} P̃^t`, a sum of matrices in the entrywise
topology. The series converges (`hasSum_accumulatedTransitions`) and
`Q = (I - P̃)⁻¹ - I` (`accumulatedTransitions_eq`).

Source: X. Sun, J. Zhang, Q. Nie, PLoS Comput. Biol. 17(3) (2021), e1008379, Methods, Eq. (7);
PMCID PMC7968745. -/
noncomputable def accumulatedTransitions : Matrix ι ι ℝ :=
  ∑' t : ℕ, C.deflatedTransitionMatrix ^ (t + 1)

/-- **Temporal progression distance.** `TPD(x, y) = ‖Q(x, ·) - Q(y, ·)‖₂`, the Euclidean distance
between rows `x` and `y` of `Q`: `√(∑_z (Q x z - Q y z)²)`.

Source: X. Sun, J. Zhang, Q. Nie, PLoS Comput. Biol. 17(3) (2021), e1008379, Methods, Eq. (8);
PMCID PMC7968745. -/
noncomputable def tpd (x y : ι) : ℝ :=
  √(∑ z, (C.accumulatedTransitions x z - C.accumulatedTransitions y z) ^ 2)

/-- **Progression score.** `s(x) = TPD(x₀, x)` relative to a root sample `x₀`.

Source: X. Sun, J. Zhang, Q. Nie, PLoS Comput. Biol. 17(3) (2021), e1008379, Methods, text before
Eq. (9); PMCID PMC7968745. -/
noncomputable def progressionScore (x₀ x : ι) : ℝ :=
  C.tpd x₀ x

/-- **Root of the trajectory.** Relative to a reference sample `x_ref` of maximal stage, `x₀` is
a root when it has the lowest stage and maximizes `TPD(x, x_ref)` over all lowest-stage samples
`x`: `x₀ ∈ argmax_{x ∈ {x_min}} TPD(x, x_ref)`.

Source: X. Sun, J. Zhang, Q. Nie, PLoS Comput. Biol. 17(3) (2021), e1008379, Methods, Eq. (9);
PMCID PMC7968745. -/
def IsProgressionRoot (xref x₀ : ι) : Prop :=
  (∀ y, C.stage y ≤ C.stage xref) ∧ (∀ y, C.stage x₀ ≤ C.stage y) ∧
    ∀ x, (∀ y, C.stage x ≤ C.stage y) → C.tpd x xref ≤ C.tpd x₀ xref

/-! ### The kernel -/

/-- Pairwise distinct profiles and `1 ≤ κ ≤ N - 1` give every local scale `ε_x > 0`, so that
every bandwidth `γ_{xy}` is finite. -/
theorem localScale_pos (hT : Function.Injective C.profile) (hκ : 1 ≤ C.neighbourRank)
    (hκN : C.neighbourRank < Fintype.card ι) (x : ι) : 0 < C.localScale x :=
  knnDistance_pos (fun _ _ hxy => dist_pos.2 (hT.ne hxy)) hκ hκN x

omit [Fintype ι] [DecidableEq ι] in
theorem stageWeight_pos (x y : ι) : 0 < C.stageWeight x y := by
  unfold stageWeight
  positivity

/-- With positive local scales the bandwidth is positive. -/
theorem bandwidth_pos {x y : ι} (hx : 0 < C.localScale x) : 0 < C.bandwidth x y := by
  have := C.stageWeight_pos x y
  unfold bandwidth
  positivity

theorem similarity_apply (x y : ι) :
    C.similarity x y = Real.exp (-(C.bandwidth x y * ‖C.profile x - C.profile y‖ ^ 2)) :=
  rfl

/-- `S(x, y) > 0` for all samples. -/
theorem similarity_pos (x y : ι) : 0 < C.similarity x y :=
  Real.exp_pos _

/-- `S(x, x) = 1`. -/
theorem similarity_self (x : ι) : C.similarity x x = 1 := by
  simp [similarity_apply]

/-- `S` is symmetric. -/
theorem isSymm_similarity : C.similarity.IsSymm := by
  refine IsSymm.ext fun x y => ?_
  simp only [similarity_apply, bandwidth, stageWeight, abs_sub_comm (C.stage x : ℝ),
    add_comm (C.localScale x ^ 2), norm_sub_rev (C.profile x)]

theorem density_pos (x : ι) : 0 < C.density x :=
  sum_pos (fun y _ => C.similarity_pos x y) ⟨x, mem_univ x⟩

theorem anisotropicKernel_apply (x y : ι) :
    C.anisotropicKernel x y = C.similarity x y / (C.density x * C.density y) :=
  rfl

/-- `H_{xy} > 0` for all samples. -/
theorem anisotropicKernel_pos (x y : ι) : 0 < C.anisotropicKernel x y := by
  have := C.similarity_pos x y
  have := C.density_pos x
  have := C.density_pos y
  rw [anisotropicKernel_apply]
  positivity

/-- `H` is symmetric. -/
theorem isSymm_anisotropicKernel : C.anisotropicKernel.IsSymm := by
  refine IsSymm.ext fun x y => ?_
  rw [anisotropicKernel_apply, anisotropicKernel_apply, C.isSymm_similarity.apply x y, mul_comm]

theorem rowNormalization_pos (x : ι) : 0 < C.rowNormalization x :=
  sum_pos (fun y _ => C.anisotropicKernel_pos x y) ⟨x, mem_univ x⟩

/-! ### The transition matrix and its stationary vector -/

/-- `P_{xy} = E(x)^{-1/2} H_{xy} E(y)^{-1/2}`, with `E(x)^{-1/2} = (√(E(x)))⁻¹`. -/
theorem transitionMatrix_apply (x y : ι) :
    C.transitionMatrix x y =
      (√(C.rowNormalization x))⁻¹ * C.anisotropicKernel x y * (√(C.rowNormalization y))⁻¹ :=
  rfl

/-- **`P` has positive entries.** -/
theorem transitionMatrix_pos (x y : ι) : 0 < C.transitionMatrix x y :=
  symmetricNormalization_pos C.anisotropicKernel_pos x y

/-- **`P` is symmetric.** -/
theorem isSymm_transitionMatrix : C.transitionMatrix.IsSymm :=
  isSymm_symmetricNormalization C.isSymm_anisotropicKernel

theorem isHermitian_transitionMatrix : C.transitionMatrix.IsHermitian :=
  isHermitian_symmetricNormalization C.isSymm_anisotropicKernel

/-- `ψ₀(x) = √(E(x)) / √(∑_y E(y))`. -/
theorem stationaryVector_apply (x : ι) :
    C.stationaryVector x = √(C.rowNormalization x) / √(∑ y, C.rowNormalization y) :=
  rfl

theorem stationaryVector_pos (x : ι) : 0 < C.stationaryVector x := by
  have h1 := Real.sqrt_pos.2 (C.rowNormalization_pos x)
  have h2 := Real.sqrt_pos.2 (sum_pos (fun y _ => C.rowNormalization_pos y) ⟨x, mem_univ x⟩)
  rw [stationaryVector_apply]
  positivity

/-- **`ψ₀` is a unit vector** (for `N ≥ 1`): `∑_x ψ₀(x)² = 1`. -/
theorem stationaryVector_dotProduct_self [Nonempty ι] :
    C.stationaryVector ⬝ᵥ C.stationaryVector = 1 :=
  sqrtRowSumUnit_dotProduct_self C.anisotropicKernel_pos

/-- **`ψ₀` is an eigenvector of `P` for the eigenvalue `1`**: `P ψ₀ = ψ₀`. -/
theorem transitionMatrix_mulVec_stationaryVector :
    C.transitionMatrix *ᵥ C.stationaryVector = C.stationaryVector :=
  symmetricNormalization_mulVec_sqrtRowSumUnit C.anisotropicKernel_pos

/-- **The eigenvalue `1` of `P` is simple and every other eigenvalue lies in `(-1, 1)`.** If
`P v = μ v` for a real number `μ` and a real vector `v ≠ 0`, then either `μ = 1` and `v` is a
multiple of `ψ₀`, or `|μ| < 1`. -/
theorem eq_smul_stationaryVector_or_abs_lt_one {μ : ℝ} {v : ι → ℝ}
    (hv : C.transitionMatrix *ᵥ v = μ • v) (hv0 : v ≠ 0) :
    (μ = 1 ∧ ∃ c : ℝ, v = c • C.stationaryVector) ∨ |μ| < 1 :=
  eq_smul_sqrtRowSumUnit_or_abs_lt_one C.anisotropicKernel_pos hv hv0

/-- **`ψ₀` is a unit eigenvector of `P` for a simple dominant eigenvalue `1`** (for `N ≥ 1`). -/
theorem isSimpleDominantUnitEigenvector [Nonempty ι] :
    IsSimpleDominantUnitEigenvector C.transitionMatrix C.stationaryVector where
  dotProduct_self_eq_one := C.stationaryVector_dotProduct_self
  mulVec_eq_self := C.transitionMatrix_mulVec_stationaryVector
  eq_smul_or_abs_lt_one μ v hv hv0 := by
    rcases C.eq_smul_stationaryVector_or_abs_lt_one hv hv0 with ⟨-, hc⟩ | hlt
    · exact Or.inl hc
    · exact Or.inr hlt

/-! ### The deflated transition matrix -/

/-- **`P̃` does not depend on the choice of `ψ₀`.** For every unit eigenvector `φ` of `P` for the
eigenvalue `1` (necessarily `φ = ± ψ₀`), `P - φ φᵀ = P̃`. -/
theorem deflation_eq_deflatedTransitionMatrix [Nonempty ι] {φ : ι → ℝ} (hφ : φ ⬝ᵥ φ = 1)
    (hPφ : C.transitionMatrix *ᵥ φ = φ) :
    deflation C.transitionMatrix φ = C.deflatedTransitionMatrix :=
  C.isSimpleDominantUnitEigenvector.deflation_eq_of_mulVec_eq_self hφ hPφ

/-- **Every eigenvalue of `P̃ = P - ψ₀ ψ₀ᵀ` lies in `(-1, 1)`.** -/
theorem abs_lt_one_of_mulVec_deflatedTransitionMatrix [Nonempty ι] {μ : ℝ} {v : ι → ℝ}
    (hv : C.deflatedTransitionMatrix *ᵥ v = μ • v) (hv0 : v ≠ 0) : |μ| < 1 :=
  C.isSimpleDominantUnitEigenvector.abs_lt_one_of_mulVec_deflation
    C.isHermitian_transitionMatrix hv hv0

/-- The spectrum of `P̃` lies in `(-1, 1)`. -/
theorem spectrum_deflatedTransitionMatrix_subset [Nonempty ι] :
    spectrum ℝ C.deflatedTransitionMatrix ⊆ Set.Ioo (-1) 1 :=
  C.isSimpleDominantUnitEigenvector.spectrum_deflation_subset C.isHermitian_transitionMatrix

/-- **The spectral radius of `P̃` is `< 1`**: every complex eigenvalue of `P̃` has modulus
`< 1`. -/
theorem spectralRadius_deflatedTransitionMatrix_lt_one [Nonempty ι] :
    spectralRadius ℂ (C.deflatedTransitionMatrix.map ((↑) : ℝ → ℂ)) < 1 :=
  C.isSimpleDominantUnitEigenvector.spectralRadius_map_ofReal_deflation_lt_one
    C.isHermitian_transitionMatrix

/-- **`I - P̃` is invertible.** -/
theorem isUnit_det_one_sub_deflatedTransitionMatrix [Nonempty ι] :
    IsUnit (1 - C.deflatedTransitionMatrix).det :=
  C.isSimpleDominantUnitEigenvector.isUnit_one_sub_deflation C.isHermitian_transitionMatrix

/-! ### Accumulated transitions -/

/-- **The series `∑_{t ≥ 1} P̃^t` converges**, entrywise, to `Q`. -/
theorem hasSum_accumulatedTransitions [Nonempty ι] :
    HasSum (fun t : ℕ => C.deflatedTransitionMatrix ^ (t + 1)) C.accumulatedTransitions :=
  (C.isSimpleDominantUnitEigenvector.hasSum_pow_succ_deflation
    C.isHermitian_transitionMatrix).summable.hasSum

/-- **Closed form of the accumulated transitions.** `Q = ∑_{t ≥ 1} P̃^t = (I - P̃)⁻¹ - I`. -/
theorem accumulatedTransitions_eq [Nonempty ι] :
    C.accumulatedTransitions = (1 - C.deflatedTransitionMatrix)⁻¹ - 1 :=
  C.isSimpleDominantUnitEigenvector.tsum_pow_succ_deflation C.isHermitian_transitionMatrix

/-- **`Q = (I - P̃)^† - I`.** For every generalized inverse `X` of `I - P̃`, that is
`(I - P̃) X (I - P̃) = I - P̃` (the Moore–Penrose inverse `(I - P̃)^†` is one), `Q = X - I`. -/
theorem accumulatedTransitions_eq_of_mul_mul_eq [Nonempty ι] {X : Matrix ι ι ℝ}
    (hX : (1 - C.deflatedTransitionMatrix) * X * (1 - C.deflatedTransitionMatrix) =
      1 - C.deflatedTransitionMatrix) :
    C.accumulatedTransitions = X - 1 := by
  rw [C.accumulatedTransitions_eq,
    ← eq_nonsing_inv_of_mul_mul_eq_self C.isUnit_det_one_sub_deflatedTransitionMatrix hX]

/-! ### Temporal progression distance -/

/-- TPD is the Euclidean distance between the rows `Q(x, ·)` and `Q(y, ·)`. -/
theorem tpd_eq_dist (x y : ι) :
    C.tpd x y = dist (WithLp.toLp 2 (C.accumulatedTransitions x))
      (WithLp.toLp 2 (C.accumulatedTransitions y)) := by
  rw [EuclideanSpace.dist_eq, tpd]
  simp [Real.dist_eq, sq_abs]

theorem tpd_nonneg (x y : ι) : 0 ≤ C.tpd x y :=
  Real.sqrt_nonneg _

/-- `TPD(x, x) = 0`. -/
@[simp]
theorem tpd_self (x : ι) : C.tpd x x = 0 := by
  simp [tpd]

/-- `TPD(x, y) = TPD(y, x)`. -/
theorem tpd_comm (x y : ι) : C.tpd x y = C.tpd y x := by
  rw [tpd_eq_dist, tpd_eq_dist, dist_comm]

/-- **Triangle inequality** `TPD(x, z) ≤ TPD(x, y) + TPD(y, z)`. -/
theorem tpd_triangle (x y z : ι) : C.tpd x z ≤ C.tpd x y + C.tpd y z := by
  simp only [tpd_eq_dist]
  exact dist_triangle _ _ _

/-- **Spectral form of `Q` and TPD as a diffusion-map distance.** Let `(λ_k, ψ_k)_k` be any
orthonormal eigenbasis of `P` (for `N ≥ 1`), `P ψ_k = λ_k ψ_k`. Then some index `k₀` has
`ψ_{k₀} = ± ψ₀` and `λ_{k₀} = 1`, every other eigenvalue has `|λ_k| < 1`,

`Q = ∑_{k ≠ k₀} (λ_k / (1 - λ_k)) ψ_k ψ_kᵀ`, and
`TPD(x, y) = √(∑_{k ≠ k₀} ((λ_k / (1 - λ_k)) (ψ_k(x) - ψ_k(y)))²)`,

the Euclidean distance between the embedded points `(λ_k / (1 - λ_k) ψ_k(x))_{k ≠ k₀}`, where
`λ_k / (1 - λ_k) = ∑_{t ≥ 1} λ_k^t` sums the diffusion map over all time scales `t`. The source
defines `Q` and TPD by Eqs. (7)–(8) and calls the eigenvectors of `P` diffusion components; the
spectral form is derived here from those definitions. -/
theorem exists_spectral_accumulatedTransitions [Nonempty ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {ev : ι → ℝ}
    (hb : ∀ k, C.transitionMatrix *ᵥ ⇑(b k) = ev k • ⇑(b k)) :
    ∃ k₀, (⇑(b k₀) = C.stationaryVector ∨ ⇑(b k₀) = -C.stationaryVector) ∧ ev k₀ = 1 ∧
      (∀ k ≠ k₀, |ev k| < 1) ∧
      C.accumulatedTransitions =
        ∑ k ∈ univ.erase k₀, (ev k / (1 - ev k)) • vecMulVec ⇑(b k) ⇑(b k) ∧
      ∀ x y, C.tpd x y = √(∑ k ∈ univ.erase k₀, (ev k / (1 - ev k) * (b k x - b k y)) ^ 2) := by
  obtain ⟨k₀, s, hss, hs, hev₀, hlt, -, hinv⟩ :=
    C.isSimpleDominantUnitEigenvector.exists_spectral_deflation C.isHermitian_transitionMatrix
      b hb
  have hQ : C.accumulatedTransitions =
      ∑ k ∈ univ.erase k₀, (ev k / (1 - ev k)) • vecMulVec ⇑(b k) ⇑(b k) := by
    rw [C.accumulatedTransitions_eq]
    exact hinv
  refine ⟨k₀, ?_, hev₀, hlt, hQ, fun x y => ?_⟩
  · rcases mul_self_eq_one_iff.1 hss with rfl | rfl
    · exact Or.inl (by rw [hs, one_smul])
    · exact Or.inr (by rw [hs, neg_one_smul])
  · rw [tpd, hQ, sum_sq_sub_rows_sum_smul_vecMulVec]

/-! ### Progression score and root -/

@[simp]
theorem progressionScore_self (x₀ : ι) : C.progressionScore x₀ x₀ = 0 :=
  C.tpd_self x₀

theorem progressionScore_nonneg (x₀ x : ι) : 0 ≤ C.progressionScore x₀ x :=
  C.tpd_nonneg x₀ x

/-- **A root exists.** For every reference sample `x_ref` of maximal stage, some lowest-stage
sample maximizes `TPD(·, x_ref)` among the lowest-stage samples. -/
theorem exists_isProgressionRoot (xref : ι) (hxref : ∀ y, C.stage y ≤ C.stage xref) :
    ∃ x₀, C.IsProgressionRoot xref x₀ := by
  obtain ⟨xmin, -, hxmin⟩ := univ.exists_min_image C.stage ⟨xref, mem_univ xref⟩
  set lowest := univ.filter fun x => ∀ y, C.stage x ≤ C.stage y
  have hne : lowest.Nonempty := ⟨xmin, by simpa [lowest] using fun y => hxmin y (mem_univ y)⟩
  obtain ⟨x₀, hx₀, hmax⟩ := lowest.exists_max_image (fun x => C.tpd x xref) hne
  refine ⟨x₀, hxref, by simpa [lowest] using hx₀, fun x hx => hmax x ?_⟩
  simpa [lowest] using hx

end TumorCohort

end Domains.Biology.CancerGenomics.TemporalProgressionDistance
