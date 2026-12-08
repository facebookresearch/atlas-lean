/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace WantedExt.Biology.LinearHebbianWanted

open Matrix Filter Topology
open scoped InnerProductSpace

/-- **Linear Hebbian correlation plasticity and unbounded norm growth.** For a real symmetric
positive semidefinite input correlation matrix `Q`, ordered nonnegative eigenvalues `lam` and an
orthonormal eigenbasis `e`, the averaged linear Hebbian equation `τ w' = Q w`, with `τ > 0`,
has a unique global forward solution from `w₀`. It is both the matrix-exponential solution and
the eigenbasis expansion. Every nonzero initial component in a positive eigenspace gives an
exponential lower bound on the Euclidean norm and forces that norm to tend to infinity.
If the leading eigenvalue is simple and its initial component is nonzero, the normalized
solution tends to the signed leading eigenvector.

Here `Q` represents the uncentered second moment `E[u uᵀ]`: for the response `v = wᵀ u`,
averaging gives `E[v u] = Q w`. This deterministic statement uses the resulting matrix data.
The dimension is positive, derivatives are taken within `[0, ∞)`, and uniqueness is on that
half-line. Strict dominance over every other eigenvalue expresses simplicity also in dimension
one, where there is no second eigenvalue.

Sources: P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 8, §8.2,
Eqs. (8.5)–(8.11), https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/;
W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics*, Cambridge University
Press, 2014, Ch. 19, §19.3.2, https://doi.org/10.1017/CBO9781107447615. -/
theorem_wanted linear_hebbian_solution_growth_and_alignment
    (n : ℕ) (hn : 0 < n) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (lam : Fin n → ℝ) (horder : Antitone lam) (hnonneg : ∀ k, 0 ≤ lam k)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hEigen : ∀ k, Q *ᵥ ⇑(e k) = lam k • ⇑(e k))
    (τ : ℝ) (hτ : 0 < τ) (w₀ : EuclideanSpace ℝ (Fin n)) :
    let first : Fin n := ⟨0, hn⟩
    let field := fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin n)) =>
      τ⁻¹ • WithLp.toLp 2 (Q *ᵥ ⇑x)
    ∃ w : ℝ → EuclideanSpace ℝ (Fin n),
      w 0 = w₀ ∧
      IsIntegralCurveOn w field (Set.Ici 0) ∧
      (∀ z : ℝ → EuclideanSpace ℝ (Fin n),
        z 0 = w₀ → IsIntegralCurveOn z field (Set.Ici 0) → Set.EqOn z w (Set.Ici 0)) ∧
      (∀ t : ℝ, 0 ≤ t →
        w t = WithLp.toLp 2 (NormedSpace.exp ((t / τ) • Q) *ᵥ ⇑w₀) ∧
        w t = ∑ k, (⟪e k, w₀⟫_ℝ * Real.exp (lam k * t / τ)) • e k) ∧
      (∀ k : Fin n, 0 < lam k → ⟪e k, w₀⟫_ℝ ≠ 0 →
        (∀ t : ℝ, 0 ≤ t → |⟪e k, w₀⟫_ℝ| * Real.exp (lam k * t / τ) ≤ ‖w t‖) ∧
        Tendsto (fun t => ‖w t‖) atTop atTop) ∧
      ((∀ k : Fin n, k ≠ first → lam k < lam first) → ⟪e first, w₀⟫_ℝ ≠ 0 →
        Tendsto (fun t => ‖w t‖⁻¹ • w t) atTop
          (𝓝 ((SignType.sign ⟪e first, w₀⟫_ℝ : ℝ) • e first)))

end WantedExt.Biology.LinearHebbianWanted
