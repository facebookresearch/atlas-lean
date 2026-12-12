/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

open Set MeasureTheory
open scoped BigOperators ContDiff

namespace WantedExt.Biology.BulkSurfaceOligomerizationWanted

noncomputable section

/-- Ambient Euclidean space for a membrane of dimension `d`. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

/-- A bounded, nonempty, open cell with smooth boundary, represented by a smooth signed-distance
function on a neighbourhood of its boundary. Its sign is negative inside the cell. The explicit
finite-volume and finite-area conditions ensure the mass integrals use finite measures. -/
structure SmoothCell (d : ℕ) where
  domain : Set (Space d)
  domain_open : IsOpen domain
  domain_bounded : Bornology.IsBounded domain
  domain_nonempty : domain.Nonempty
  tube : Set (Space d)
  tube_open : IsOpen tube
  boundary_subset : frontier domain ⊆ tube
  distance : Space d → ℝ
  distance_smooth : ContDiffOn ℝ ∞ distance tube
  inside : ∀ x ∈ tube, x ∈ domain ↔ distance x < 0
  boundary : ∀ x ∈ tube, x ∈ frontier domain ↔ distance x = 0
  unit_gradient : ∀ x ∈ tube, ‖gradient distance x‖ = 1
  volume_pos : 0 < volume domain
  volume_finite : volume domain < ⊤
  area_finite : (Measure.euclideanHausdorffMeasure d : Measure (Space d))
    (frontier domain) < ⊤

/-- The outward unit normal on the membrane. -/
def outwardNormal {d : ℕ} (C : SmoothCell d) (x : Space d) : Space d :=
  gradient C.distance x

/-- Laplace–Beltrami operator on the boundary, evaluated on a smooth ambient extension `g`.
For signed distance `ρ`, this is `Δg − Hess(g)(n,n) − (Δρ) ∂ₙg`. The sign convention is
`Δ = div grad`. -/
def surfaceLaplacian {d : ℕ} (C : SmoothCell d) (g : Space d → ℝ) (x : Space d) : ℝ :=
  Laplacian.laplacian g x -
    (fderiv ℝ (fderiv ℝ g) x (outwardNormal C x)) (outwardNormal C x) -
    Laplacian.laplacian C.distance x * fderiv ℝ g x (outwardNormal C x)

/-- Positive diffusion, binding, recruitment, dimerization, attachment, and release rates.
The release rate `k j` is used for oligomers of sizes `2` through `N`. -/
structure Parameters (N : ℕ) where
  Du : ℝ
  D : ℕ → ℝ
  k0 : ℝ
  kb : ℝ
  kd : ℝ
  km : ℝ
  kg : ℝ
  k : ℕ → ℝ
  Du_pos : 0 < Du
  D_pos : ∀ j ∈ Finset.Icc 1 N, 0 < D j
  k0_pos : 0 < k0
  kb_pos : 0 < kb
  kd_pos : 0 < kd
  km_pos : 0 < km
  kg_pos : 0 < kg
  k_pos : ∀ j ∈ Finset.Icc 2 N, 0 < k j

/-- Recruitment-feedback binding flux `(k₀ + k_b a_N) u − k_d a₁`, positive from the cytosol onto
the membrane. -/
def bindingFlux {N : ℕ} (P : Parameters N) (u a1 aN : ℝ) : ℝ :=
  (P.k0 + P.kb * aN) * u - P.kd * a1

/-- Surface reaction terms, used with `3 ≤ N` (`f` is `bindingFlux`): for the monomer
`f − 2 k_m a₁² + 2 k₂ a₂ − k_g a₁ ∑_{l=2}^{N-1} a_l + ∑_{l=3}^{N} k_l a_l`; for the dimer
`k_m a₁² − k_g a₁ a₂ − k₂ a₂ + k₃ a₃`; for `3 ≤ j ≤ N - 1`
`k_g a₁ a_{j-1} − k_g a₁ a_j − k_j a_j + k_{j+1} a_{j+1}`; for the largest oligomer
`k_g a₁ a_{N-1} − k_N a_N`. -/
def reaction {N : ℕ} (P : Parameters N) (u : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 1 then
    bindingFlux P u (a 1) (a N) - 2 * P.km * a 1 ^ 2 + 2 * P.k 2 * a 2 -
      P.kg * a 1 * (∑ l ∈ Finset.Icc 2 (N - 1), a l) +
      ∑ l ∈ Finset.Icc 3 N, P.k l * a l
  else if j = 2 then
    P.km * a 1 ^ 2 - P.kg * a 1 * a 2 - P.k 2 * a 2 + P.k 3 * a 3
  else if j = N then
    P.kg * a 1 * a (N - 1) - P.k N * a N
  else
    P.kg * a 1 * a (j - 1) - P.kg * a 1 * a j - P.k j * a j +
      P.k (j + 1) * a (j + 1)

/-- Classical solutions, in ambient-extension coordinates, of `∂ₜu = D_u Δu` in the cell with
`−D_u ∂ₙu = f(u, a₁, a_N)` on the membrane and `∂ₜa_j = D_j Δ_Γ a_j + R_j(u, a)` on the membrane for
`1 ≤ j ≤ N`, all for `t > 0` (`f` is `bindingFlux`, `Δ_Γ` is `surfaceLaplacian`, `R_j` is
`reaction`). They are continuous up to time zero, `C²` in space for positive times, and `C¹` in time
with jointly continuous time derivatives on the compact bulk closure and membrane. The surface
fields are restrictions of ambient extensions; no bulk evolution is imposed on those extensions. -/
structure IsClassicalSolution {d N : ℕ} (C : SmoothCell d) (P : Parameters N)
    (u : ℝ → Space d → ℝ) (a : ℕ → ℝ → Space d → ℝ) : Prop where
  neighbourhood : ∃ V : Set (Space d), IsOpen V ∧ closure C.domain ⊆ V ∧
    (∀ t > 0, ContDiffOn ℝ 2 (u t) V) ∧
    (∀ j ∈ Finset.Icc 1 N, ∀ t > 0, ContDiffOn ℝ 2 (a j t) C.tube)
  bulk_continuous : ContinuousOn (fun p : ℝ × Space d => u p.1 p.2)
    (Ici 0 ×ˢ closure C.domain)
  surface_continuous : ∀ j ∈ Finset.Icc 1 N,
    ContinuousOn (fun p : ℝ × Space d => a j p.1 p.2) (Ici 0 ×ˢ frontier C.domain)
  bulk_time : ∀ t > 0, ∀ x ∈ closure C.domain,
    DifferentiableAt ℝ (fun s => u s x) t
  surface_time : ∀ j ∈ Finset.Icc 1 N, ∀ t > 0, ∀ x ∈ frontier C.domain,
    DifferentiableAt ℝ (fun s => a j s x) t
  bulk_time_continuous : ContinuousOn
    (fun p : ℝ × Space d => deriv (fun s => u s p.2) p.1)
    (Ioi 0 ×ˢ closure C.domain)
  surface_time_continuous : ∀ j ∈ Finset.Icc 1 N, ContinuousOn
    (fun p : ℝ × Space d => deriv (fun s => a j s p.2) p.1)
    (Ioi 0 ×ˢ frontier C.domain)
  bulk_equation : ∀ t > 0, ∀ x ∈ C.domain,
    deriv (fun s => u s x) t = P.Du * Laplacian.laplacian (u t) x
  boundary_equation : ∀ t > 0, ∀ x ∈ frontier C.domain,
    -P.Du * fderiv ℝ (u t) x (outwardNormal C x) =
      bindingFlux P (u t x) (a 1 t x) (a N t x)
  surface_equation : ∀ j ∈ Finset.Icc 1 N, ∀ t > 0, ∀ x ∈ frontier C.domain,
    deriv (fun s => a j s x) t =
      P.D j * surfaceLaplacian C (a j t) x + reaction P (u t x) (fun l => a l t x) j

/-- Classical solutions of the well-mixed reduced model: for `t > 0`,
`|Ω| U'(t) = −∫_Γ f(U(t), a₁, a_N) ds` and `∂ₜa_j = D_j Δ_Γ a_j + R_j(U(t), a)` on the membrane for
`1 ≤ j ≤ N` (`f` is `bindingFlux`, `Δ_Γ` is `surfaceLaplacian`, `R_j` is `reaction`); the surface
fields have classical ambient extensions. The parameter `Du` is unused in these reduced
equations. -/
structure IsClassicalReducedSolution {d N : ℕ} (C : SmoothCell d) (P : Parameters N)
    (U : ℝ → ℝ) (a : ℕ → ℝ → Space d → ℝ) : Prop where
  cytosol_continuous : ContinuousOn U (Ici 0)
  cytosol_time : ∀ t > 0, DifferentiableAt ℝ U t
  surface_space : ∀ j ∈ Finset.Icc 1 N, ∀ t > 0,
    ContDiffOn ℝ 2 (a j t) C.tube
  surface_continuous : ∀ j ∈ Finset.Icc 1 N,
    ContinuousOn (fun p : ℝ × Space d => a j p.1 p.2) (Ici 0 ×ˢ frontier C.domain)
  surface_time : ∀ j ∈ Finset.Icc 1 N, ∀ t > 0, ∀ x ∈ frontier C.domain,
    DifferentiableAt ℝ (fun s => a j s x) t
  surface_time_continuous : ∀ j ∈ Finset.Icc 1 N, ContinuousOn
    (fun p : ℝ × Space d => deriv (fun s => a j s p.2) p.1)
    (Ioi 0 ×ˢ frontier C.domain)
  cytosol_equation : ∀ t > 0,
    (volume C.domain).toReal * deriv U t =
      -(∫ x in frontier C.domain, bindingFlux P (U t) (a 1 t x) (a N t x)
        ∂(Measure.euclideanHausdorffMeasure d))
  surface_equation : ∀ j ∈ Finset.Icc 1 N, ∀ t > 0, ∀ x ∈ frontier C.domain,
    deriv (fun s => a j s x) t =
      P.D j * surfaceLaplacian C (a j t) x + reaction P (U t) (fun l => a l t x) j

/-- The number of ligand molecules bound to the membrane, counting each `j`-mer `j` times. -/
def membraneMass {d : ℕ} (C : SmoothCell d) (N : ℕ)
    (a : ℕ → ℝ → Space d → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 N, (j : ℝ) *
    ∫ x in frontier C.domain, a j t x ∂(Measure.euclideanHausdorffMeasure d)

/-- Total ligand molecule count in the cytosol and on the membrane. -/
def totalMass {d : ℕ} (C : SmoothCell d) (N : ℕ) (u : ℝ → Space d → ℝ)
    (a : ℕ → ℝ → Space d → ℝ) (t : ℝ) : ℝ :=
  (∫ x in C.domain, u t x) + membraneMass C N a t

/-- Cytosolic concentration determined nonlocally by membrane mass and total mass:
`|Ω|⁻¹ (M₀ − membraneMass(t))`. -/
def closedCytosol {d : ℕ} (C : SmoothCell d) (N : ℕ)
    (a : ℕ → ℝ → Space d → ℝ) (M0 t : ℝ) : ℝ :=
  (volume C.domain).toReal⁻¹ * (M0 - membraneMass C N a t)

/-- **Mass conservation and the well-mixed closure.** Classical solutions of the bulk–surface
oligomerization system conserve the total number of ligand molecules for all nonnegative times.
Independently, classical solutions of the well-mixed reduced model conserve
`U(t) |Ω| + membraneMass(t)`. Its cytosolic balance is
`|Ω| U'(t) = -∫Γ bindingFlux(U(t), a₁, aN)`. Conservation expresses `U(t)` as the
domain-volume inverse times initial total mass minus membrane mass, yielding a closed nonlocal
reaction–diffusion system on the membrane.

The displayed separate dimer equation contains `a₃`, so this formulation uses `N ≥ 3`; the
intermediate range is empty for `N = 3`. A smooth signed-distance neighbourhood represents the
source's bounded smooth boundary. Nonempty finite positive bulk volume, finite surface area, and
classical spatial and temporal regularity are explicit; they ensure the mass integrals are finite.
The concentration fields are real valued with no sign restriction (the source takes all parameters
and variables to be non-negative). Ambient extensions represent the boundary trace and induced
Laplace–Beltrami operator. The reduced model has its own evolving cytosolic concentration and
imposes neither the finite-diffusion bulk equation nor its Robin condition. This states the source's
well-mixed reduction, without asserting convergence as cytosolic diffusivity tends to infinity.

Source: L. M. Stolerman, M. Getz, S. G. Llewellyn Smith, M. Holst, P. Rangamani,
"Stability Analysis of a Bulk–Surface Reaction Model for Membrane Protein Clustering",
Bulletin of Mathematical Biology 82 (2020), 30, https://doi.org/10.1007/s11538-020-00703-4.
Model equations, Proposition 2.1 and "System Reduction when Dᵤ → ∞" in Section 2 of the
arXiv version: https://doi.org/10.48550/arXiv.1908.05214. -/
theorem_wanted totalMass_eq_initial_and_wellMixedClosure {d N : ℕ} (hN : 3 ≤ N)
    (C : SmoothCell d) (P : Parameters N) :
    (∀ (u : ℝ → Space d → ℝ) (a : ℕ → ℝ → Space d → ℝ)
      (hsol : IsClassicalSolution C P u a),
      ∀ t ≥ 0, totalMass C N u a t = totalMass C N u a 0) ∧
    (∀ (U : ℝ → ℝ) (a : ℕ → ℝ → Space d → ℝ)
      (hred : IsClassicalReducedSolution C P U a),
      let M0 := U 0 * (volume C.domain).toReal + membraneMass C N a 0
      (∀ t ≥ 0, U t * (volume C.domain).toReal + membraneMass C N a t = M0) ∧
      (∀ t ≥ 0, U t = closedCytosol C N a M0 t) ∧
      (∀ j ∈ Finset.Icc 1 N, ∀ t > 0, ∀ x ∈ frontier C.domain,
        deriv (fun s => a j s x) t = P.D j * surfaceLaplacian C (a j t) x +
          reaction P (closedCytosol C N a M0 t) (fun l => a l t x) j))

end

end WantedExt.Biology.BulkSurfaceOligomerizationWanted
