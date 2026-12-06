/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace WantedExt.Biology.AnisotropicParallelLinesWanted

/-- Direction of smallest stress of the spatially homogeneous tensor field: `s = (0, 1)`. -/
noncomputable def sVec : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]

/-- Direction of largest stress of the spatially homogeneous tensor field: `l = (1, 0)`. -/
noncomputable def lVec : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]

/-- Action of the spatially homogeneous stress tensor field
`T = χ s ⊗ s + l ⊗ l`, with `s = (0, 1)` and `l = (1, 0)`, on a displacement vector.
Düring, Gottschlich, Huckemann, Kreusser and Schönlieb (arXiv:1711.07417, eq. (1.4)) take
`χ ∈ [0, 1]`; here `χ` is any real number. -/
noncomputable def anisoTensor (χ : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (χ * inner ℝ sVec d) • sVec + (inner ℝ lVec d) • lVec

/-- Kücken–Champod interaction force `F(d, T) = fR(‖d‖) d + fA(‖d‖) T d`, the sum of the
repulsion force `FR(d) = fR(‖d‖) d` and the attraction force `FA(d, T) = fA(‖d‖) T d`, where
`T = χ s ⊗ s + l ⊗ l` is the stress tensor of `anisoTensor` with parameter `χ`, `s = (0, 1)`
and `l = (1, 0)`. Düring, Gottschlich, Huckemann, Kreusser and Schönlieb (arXiv:1711.07417,
eq. (1.4)) take `χ ∈ [0, 1]`; here `χ` is any real number. -/
noncomputable def kuckenChampodForce (fR fA : ℝ → ℝ) (χ : ℝ)
    (d : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  fR ‖d‖ • d + fA ‖d‖ • anisoTensor χ d

/-- Directional (bio-inspired) interaction force
`F(d, T) = fs(‖d‖) (s ⬝ d) s + fl(‖d‖) (l ⬝ d) l`, with separate radial coefficients
along `s = (0, 1)` and `l = (1, 0)`. -/
noncomputable def directionalForce (fs fl : ℝ → ℝ)
    (d : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (fs ‖d‖ * inner ℝ sVec d) • sVec + (fl ‖d‖ * inner ℝ lVec d) • lVec

/-- Minimum-image displacement on the unit torus: each coordinate `t` of `d` is wrapped to
`[-1/2, 1/2)` via `t - round t`, so interactions see the periodic displacement of two
particles on `𝕋²` rather than the raw difference of their representatives. -/
noncomputable def torusDisp (d : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i => (EuclideanSpace.equiv (Fin 2) ℝ) d i -
      (round ((EuclideanSpace.equiv (Fin 2) ℝ) d i) : ℝ))

/-- A configuration `x` of `N` particles on the unit torus is a steady state of the particle
model for the force `F` when the interaction velocity vanishes at every particle, that is
`∑ k ≠ j, F (torusDisp (x j - x k)) = 0` for all `j` (the `1 / N` prefactor is nonzero).
Positions are representatives in `[0, 1)²`, and each pairwise interaction uses the periodic
minimum-image displacement `torusDisp`, as the source's cancellation argument requires. -/
noncomputable def IsSteadyState {N : ℕ}
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ j, ∑ k ∈ Finset.univ.erase j, F (torusDisp (x j - x k)) = 0

/-- The constellation of `n` parallel equidistant vertical lines at spacing `1 / n`, each
carrying `m` uniformly spaced particles: particle `j` sits at
`((j - j % m) / (n * m), (j % m) / m)`, so line `q` holds the particles with
`j / m = q` at second coordinates `r / m` for `r = 0, …, m - 1`. -/
noncomputable def lineConfig (n m : ℕ) : Fin (n * m) → EuclideanSpace ℝ (Fin 2) :=
  fun j => (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![((j.val - j.val % m : ℕ) : ℝ) / ((n * m : ℕ) : ℝ),
      ((j.val % m : ℕ) : ℝ) / (m : ℝ)]

/-- **Parallel-line steady states of the anisotropic interaction model
(Düring–Gottschlich–Huckemann–Kreusser–Schönlieb, arXiv:1711.07417, Section 3.1,
Proposition 3.1).**
On the unit torus with the spatially homogeneous stress tensor field given by `s = (0, 1)`
and `l = (1, 0)`, let `n ≥ 1` (so the line spacing `d = 1 / n` lies in `(0, 1]`) and let the
number of particles be `N = n * m` with `m ≥ 1` (so `N / n = m ∈ ℕ`). Then the `n` parallel
equidistant vertical lines at spacing `d`, each carrying `m = N / n` uniformly spaced
particles (`lineConfig`), form a steady state of the particle model for either force family:
the Kücken–Champod force (`kuckenChampodForce`, with `χ ∈ [0, 1]`) and the directional
bio-inspired force (`directionalForce`). Pairwise interactions use the periodic minimum-image
displacement `torusDisp`, as the source's proof (periodic boundary conditions) requires. The
finite-range hypotheses `hKC` and `hDir` are the source's standing finite-range assumption
(2.8) of Section 2.3 (both forces vanish for `‖d‖ ≥ 1 / 2`), which Proposition 3.1 inherits and
its proof uses together with the oddness of the forces.

Source: B. Düring, C. Gottschlich, S. Huckemann, L. M. Kreusser and C.-B. Schönlieb, "An Anisotropic
Interaction Model for Simulating Fingerprints", arXiv:1711.07417 (2017), Section 1 (particle model
and forces), Section 2 (force coefficients, general setting), Section 3.1 (Proposition 3.1),
https://doi.org/10.48550/arXiv.1711.07417. -/
public theorem_wanted parallelLines_steadyState (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (fR fA fs fl : ℝ → ℝ) (χ : ℝ) (hχ₀ : 0 ≤ χ) (hχ₁ : χ ≤ 1)
    (hKC : ∀ d : EuclideanSpace ℝ (Fin 2), 1 / 2 ≤ ‖d‖ →
      kuckenChampodForce fR fA χ d = 0)
    (hDir : ∀ d : EuclideanSpace ℝ (Fin 2), 1 / 2 ≤ ‖d‖ →
      directionalForce fs fl d = 0) :
    IsSteadyState (kuckenChampodForce fR fA χ) (lineConfig n m) ∧
    IsSteadyState (directionalForce fs fl) (lineConfig n m)

end WantedExt.Biology.AnisotropicParallelLinesWanted
