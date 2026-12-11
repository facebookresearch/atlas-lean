/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.ConnectomeLaplacian
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.ODE.Basic

@[expose] public section

namespace WantedExt.Biology.Neuroscience.ConnectomeNetworkDiffusionWanted

open scoped BigOperators RealInnerProductSpace
open Matrix

/-- **Eigenmode relaxation of the connectome network diffusion model.** Let `V` be the finite
set of `N ≥ 2` regions of a structural connectome with symmetric nonnegative weights `W`, zero
diagonal and positive strengths `dᵢ = ∑ⱼ Wᵢⱼ`. Assume the graph of positive weights is connected.
Write `L = D⁻¹ᐟ² (D − W) D⁻¹ᐟ²` for the normalized Laplacian, with `D = diag(dᵢ)`. Let `u`
be any orthonormal eigenbasis of `L`, indexed in increasing eigenvalue order, so index zero
in Lean is the paper's index one. The eigenvalue there is zero, and all remaining eigenvalues
are strictly positive and at most two.

For any positive diffusivity `β` and initial vector `x₀`, the curve `x(t) = exp(−β t L) x₀`
is the unique solution of `x' = −β L x`, `x(0) = x₀`, on `t ≥ 0`. Its eigenmode expansion is
`⟪u₀, x₀⟫ u₀ + ∑ₖ₌₁ᴺ⁻¹ exp(−β t λₖ) ⟪uₖ, x₀⟫ uₖ`. At zero the ODE uses a right derivative;
uniqueness compares solutions only on the nonnegative half-line, not their extensions to
negative times. `β > 0` is the source's diffusivity hypothesis; no clause needs it: the
solution, its uniqueness and its expansion hold for every real `β`.

Sources: A. Raj, A. Kuceyeski and M. Weiner, “A network diffusion model of disease progression
in dementia”, *Neuron* 73(6) (2012), 1204–1215, Eqs. (2)–(5),
https://doi.org/10.1016/j.neuron.2011.12.040, for the evolution and modal expansion;
F. Abdelnour, H. U. Voss and A. Raj, “Network diffusion accurately models the relationship between
structural and functional brain connectivity networks”, *NeuroImage* 90 (2014), 335–347,
§2.4, Eqs. (4)–(5) and the solution following them, https://doi.org/10.1016/j.neuroimage.2013.12.039,
for the symmetric normalization, matrix-exponential solution and spectral bounds. The sources
do not prove the uniqueness clause. The single zero mode and positivity of the other modes
use the connected case of `Connectome.normalizedLaplacian_spectrum`. -/
public theorem_wanted connectome_network_diffusion {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (hw : ∀ i j, 0 ≤ W i j) (hdiag : ∀ i, W i i = 0)
    (hd : ∀ i, 0 < WeightedGraphSignal.degree W i) (hN : 2 ≤ Fintype.card V)
    (hconn : (Connectome.posWeightGraph W).Connected) (β : ℝ) (_hβ : 0 < β)
    (u : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (eigenvalue : Fin (Fintype.card V) → ℝ) (hOrder : Monotone eigenvalue)
    (hMode : ∀ k, (WeightedGraphSignal.normalized W).toEuclideanLin (u k) = eigenvalue k • u k)
    (x₀ : EuclideanSpace ℝ V) :
    let L := WeightedGraphSignal.normalized W
    let zeroMode : Fin (Fintype.card V) := ⟨0, lt_of_lt_of_le (by decide) hN⟩
    let rhs := fun (_ : ℝ) (x : EuclideanSpace ℝ V) => (-β) • L.toEuclideanLin x
    let x := fun t : ℝ => (NormedSpace.exp ((-β * t) • L)).toEuclideanLin x₀
    eigenvalue zeroMode = 0 ∧ (∀ k ≠ zeroMode, 0 < eigenvalue k ∧ eigenvalue k ≤ 2) ∧
      x 0 = x₀ ∧ IsIntegralCurveOn x rhs (Set.Ici 0) ∧
      (∀ y : ℝ → EuclideanSpace ℝ V, y 0 = x₀ → IsIntegralCurveOn y rhs (Set.Ici 0) →
        Set.EqOn y x (Set.Ici 0)) ∧
      ∀ t : ℝ, 0 ≤ t → x t =
        ⟪u zeroMode, x₀⟫ • u zeroMode +
          ∑ k ∈ Finset.univ.erase zeroMode, (Real.exp (-β * t * eigenvalue k) * ⟪u k, x₀⟫) • u k

end WantedExt.Biology.Neuroscience.ConnectomeNetworkDiffusionWanted
