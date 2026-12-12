/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Topology.Connected.PathConnected
public import Domains.Chemistry.PotentialEnergySurfaces.PESModels

/-! # Murrell–Laidler index-1 theorem for chemical transition states -/

@[expose] public section

open Domains.Chemistry.PotentialEnergySurfaces

namespace WantedExt.Chemistry.PotentialEnergySurfaces

/-- The Morse index of a self-adjoint operator on `ℝ^m` is the number of its negative eigenvalues
counted with multiplicity: `morseIndex A` (the largest dimension of a subspace on which
`w ↦ ⟪A w, w⟫` is negative definite) equals the number of indices `i` with `λ_i(A) < 0`, where
`λ_i(A)` are the eigenvalues of `A` listed with multiplicity by the spectral theorem. This
identifies the index used below with the chemists' count of negative Hessian eigenvalues.

Sources: J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press
(1963), §2; J. N. Murrell and K. J. Laidler, *Symmetries of activated complexes*, Transactions of
the Faraday Society 64 (1968) 371, <https://doi.org/10.1039/tf9686400371>. -/
public theorem_wanted morseIndex_eq_card_neg_eigenvalues {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hA : (A : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).IsSymmetric) :
    morseIndex A =
      (Finset.univ.filter fun i : Fin m => hA.eigenvalues finrank_euclideanSpace_fin i < 0).card

/-- Invariance of the index under linear changes of coordinates (in particular passage to
mass-weighted coordinates). Let `U ⊆ ℝ^m` be open, `V` of class `C²` on `U`, and `xstar ∈ U` a
nondegenerate critical point of `V`. For every invertible linear map `L` of `ℝ^m`, the point
`L xstar` is a nondegenerate critical point of the potential `V ∘ L⁻¹` expressed in the new
coordinates `y = L x`, with the same Morse index (Sylvester's law of inertia).

Sources: J. N. Murrell and K. J. Laidler, *Symmetries of activated complexes*, Transactions of
the Faraday Society 64 (1968) 371, <https://doi.org/10.1039/tf9686400371>; J. Milnor, *Morse
Theory*, Princeton University Press (1963), §2. -/
public theorem_wanted morseIndex_comp_continuousLinearEquiv {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (hV : ContDiffOn ℝ 2 V U)
    (xstar : EuclideanSpace ℝ (Fin m)) (hxU : xstar ∈ U)
    (hcrit : IsNondegenerateCriticalPoint V xstar)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsNondegenerateCriticalPoint (V ∘ L.symm) (L xstar) ∧
      morseIndex (hessian (V ∘ L.symm) (L xstar)) = morseIndex (hessian V xstar)

/-- Part 1 (local sublevel sets). Let `U ⊆ ℝ^m` be open, `V` of class `C²` on `U`, and
`xstar ∈ U` a nondegenerate critical point of index `k` with value `c* = V xstar`. For every
sufficiently small `r > 0` the set `N_r = {x : |x - xstar| < r, V x < c*}` (Euclidean norm)
is empty if `k = 0`; has exactly two path components if `k = 1` (there are `a, b ∈ N_r` that
cannot be joined by a path in `N_r`, while every point of `N_r` can be joined in `N_r` to `a`
or to `b`); and is nonempty and path-connected if `k ≥ 2`.

Sources: J. N. Murrell and K. J. Laidler, *Symmetries of activated complexes*, Transactions of
the Faraday Society 64 (1968) 371, <https://doi.org/10.1039/tf9686400371>; J. Milnor, *Morse
Theory*, Princeton University Press (1963), §2 (Morse lemma). -/
public theorem_wanted local_sublevel_path_components {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (hV : ContDiffOn ℝ 2 V U)
    (xstar : EuclideanSpace ℝ (Fin m)) (hxU : xstar ∈ U)
    (hcrit : IsNondegenerateCriticalPoint V xstar) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
      (morseIndex (hessian V xstar) = 0 →
        Metric.ball xstar r ∩ {x | V x < V xstar} = ∅) ∧
      (morseIndex (hessian V xstar) = 1 →
        ∃ a ∈ Metric.ball xstar r ∩ {x | V x < V xstar},
          ∃ b ∈ Metric.ball xstar r ∩ {x | V x < V xstar},
            ¬ JoinedIn (Metric.ball xstar r ∩ {x | V x < V xstar}) a b ∧
            ∀ x ∈ Metric.ball xstar r ∩ {x | V x < V xstar},
              JoinedIn (Metric.ball xstar r ∩ {x | V x < V xstar}) x a ∨
                JoinedIn (Metric.ball xstar r ∩ {x | V x < V xstar}) x b) ∧
      (2 ≤ morseIndex (hessian V xstar) →
        (Metric.ball xstar r ∩ {x | V x < V xstar}).Nonempty ∧
          IsPathConnected (Metric.ball xstar r ∩ {x | V x < V xstar}))

/-- Part 2 (Murrell–Laidler index-1 theorem). Let `U ⊆ ℝ^m` be open and path-connected, `V` of
class `C²` on `U`, and `A, B ∈ U`. Let `c` be the minimax value over continuous paths in `U` from
`A` to `B`, encoded by: every such path reaches the level `c` somewhere (`hc`), and the path `γ`
attains its maximum `c` (`hγmax`, `htop`), so `c = inf_γ max_t V(γ(t))` and `γ` is a minimax
path. Suppose `V A < c`, `V B < c`, the value `c` is attained along `γ` at exactly one parameter
`tstar`, and `γ tstar` is a nondegenerate critical point. Then `γ tstar` has Morse index exactly
`1`. Both hypotheses on the top point matter: a degenerate top (monkey saddle
`x₁³ - 3 x₁ x₂²`) need not have index `1`.

Sources: J. N. Murrell and K. J. Laidler, *Symmetries of activated complexes*, Transactions of
the Faraday Society 64 (1968) 371, <https://doi.org/10.1039/tf9686400371>. -/
public theorem_wanted murrellLaidler_index_eq_one {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U) (hUc : IsPathConnected U)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (hV : ContDiffOn ℝ 2 V U)
    (A B : EuclideanSpace ℝ (Fin m)) (c : ℝ) (γ : Path A B) (hγU : ∀ t, γ t ∈ U)
    (hc : ∀ δ : Path A B, (∀ t, δ t ∈ U) → ∃ t, c ≤ V (δ t))
    (hγmax : ∀ t, V (γ t) ≤ c) (tstar : unitInterval) (htop : V (γ tstar) = c)
    (huniq : ∀ t, V (γ t) = c → t = tstar) (hA : V A < c) (hB : V B < c)
    (hcrit : IsNondegenerateCriticalPoint V (γ tstar)) :
    morseIndex (hessian V (γ tstar)) = 1

end WantedExt.Chemistry.PotentialEnergySurfaces
