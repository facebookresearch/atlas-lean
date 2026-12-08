/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Scale separation of local excitatory–inhibitory eigenvalues

Li and Wang study a multiarea firing-rate model in which each of `n` areas has an excitatory
rate and an inhibitory rate. In the linear (suprathreshold) regime the rates obey
`ν̇ = Wν + I` with a block coupling matrix `W` whose diagonal `n × n` blocks `D_pq` carry
the local (intra-areal) couplings. With long-range projections removed, the disconnected-areas
matrix is `D = ⟦D_EE, D_EI; D_IE, D_II⟧` with diagonal blocks. For a small parameter `ε`
(in the cortical model the ratio `(β_E/τ_E)/(β_I/τ_I)` of excitatory to inhibitory gain rates),
the local blocks satisfy: `D_II` and `D_IE` are of exact order one (diagonal entries bounded
and bounded away from `0` uniformly in `ε`), and `D_EI = O(ε)`, `D_EE = O(ε)` (their
Proposition 1); `D_II` has strictly negative diagonal entries, as in the cortical model. Then
`D` has `n` eigenvalues of order `O(ε)` (the slow pool) and `n` eigenvalues of order `O(1)`
(the fast pool), with the explicit
block diagonalization `D = PΛP⁻¹` of the proposition: `P = ⟦I + AB, -A; -B, I⟧` and
`Λ = ⟦Λ_U, 0; 0, Λ_L⟧`, where `A = -D_EI D_II⁻¹ + O(ε²)`, `B = D_IE D_II⁻¹ + O(ε)`,
`Λ_U = D_EE - D_EI D_II⁻¹ D_IE + O(ε²) = O(ε)` and
`Λ_L = D_II + D_EI D_II⁻¹ D_IE + O(ε²) = O(1)`.

The formalization quantifies the small parameter over positive reals near `0` (`𝓝[>] 0`) and
renders matrix orders entrywise (all blocks are diagonal). The hypothesis `0 < n` is supplied
(the source has `n ≥ 1` areas).

Sources: S. Li and X.-J. Wang, "Hierarchical timescales in the neocortex: Mathematical
mechanism and biological insights", Proc. Natl. Acad. Sci. USA 119 (2022), e2110274119,
Eqs. 1–5 and Proposition 1. https://doi.org/10.1073/pnas.2110274119
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace WantedExt.Biology.HierarchicalTimescalesWanted

open Filter Topology Asymptotics

/-- **Local coupling matrix.** The disconnected-areas coupling matrix
`D = ⟦D_EE, D_EI; D_IE, D_II⟧`, built from the diagonals `dEE`, `dEI`, `dIE`, `dII` of its
diagonal `n × n` blocks.

Source: S. Li and X.-J. Wang, *Hierarchical timescales in the neocortex: Mathematical mechanism
and biological insights*, Proc. Natl. Acad. Sci. USA 119 (2022), e2110274119, Eqs. 1–5,
https://doi.org/10.1073/pnas.2110274119. -/
def localMatrix (n : ℕ) (dEE dEI dIE dII : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal dEE) (Matrix.diagonal dEI)
    (Matrix.diagonal dIE) (Matrix.diagonal dII)

/-- **Similarity transform matrix.** The similarity transform `P = ⟦I + AB, -A; -B, I⟧`, built
from the diagonals `A`, `B` of its diagonal `n × n` blocks.

Source: S. Li and X.-J. Wang, *Hierarchical timescales in the neocortex: Mathematical mechanism
and biological insights*, Proc. Natl. Acad. Sci. USA 119 (2022), e2110274119, Proposition 1,
https://doi.org/10.1073/pnas.2110274119. -/
def simMatrix (n : ℕ) (A B : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (1 + Matrix.diagonal A * Matrix.diagonal B)
    (-Matrix.diagonal A) (-Matrix.diagonal B) 1

/-- **Scale-separated block matrix.** The block-diagonal matrix `Λ = ⟦Λ_U, 0; 0, Λ_L⟧`, built
from the diagonals `lamU`, `lamL` of its diagonal `n × n` blocks.

Source: S. Li and X.-J. Wang, *Hierarchical timescales in the neocortex: Mathematical mechanism
and biological insights*, Proc. Natl. Acad. Sci. USA 119 (2022), e2110274119, Proposition 1,
https://doi.org/10.1073/pnas.2110274119. -/
def sepMatrix (n : ℕ) (lamU lamL : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal lamU) 0 0 (Matrix.diagonal lamL)

/-- **Scale separation of local excitatory–inhibitory eigenvalues** (Li and Wang 2022,
Proposition 1, disconnected areas). Let the diagonal blocks of `D` satisfy, for small positive
`ε`: `D_II` has strictly negative diagonal entries bounded and bounded away from `0`
uniformly in `ε` (`hII`); `D_IE` has diagonal entries bounded and bounded away from `0`
uniformly in `ε` (`hIE`); `D_EE = O(ε)` (`hEE`); `D_EI = O(ε)` (`hEI`). Then there are
diagonals `A`, `B`, `lamU`, `lamL` with `A = -D_EI D_II⁻¹ + O(ε²)`,
`B = D_IE D_II⁻¹ + O(ε)`, `Λ_U = D_EE - D_EI D_II⁻¹ D_IE + O(ε²) = O(ε)` and
`Λ_L = D_II + D_EI D_II⁻¹ D_IE + O(ε²) = O(1)`, such that for small positive `ε` the matrix
`P` is invertible, `D = PΛP⁻¹`, and `D` has the `n` eigenvalues `Λ_U` of order `O(ε)` and
the `n` eigenvalues `Λ_L` of order `O(1)`.

Source: Li and Wang (2022), Proposition 1. -/
theorem_wanted eigenvalue_scale_separation {n : ℕ} (hn : 0 < n)
    (dEE dEI dIE dII : ℝ → Fin n → ℝ)
    (hII : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i,
      dII ε i < 0 ∧ c ≤ |dII ε i| ∧ |dII ε i| ≤ C)
    (hIE : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i,
      c ≤ |dIE ε i| ∧ |dIE ε i| ≤ C)
    (hEE : ∀ i, (fun ε => dEE ε i) =O[𝓝[>] (0 : ℝ)] fun ε => ε)
    (hEI : ∀ i, (fun ε => dEI ε i) =O[𝓝[>] (0 : ℝ)] fun ε => ε) :
    ∃ A B lamU lamL : ℝ → Fin n → ℝ,
      (∀ i, (fun ε => A ε i + dEI ε i / dII ε i)
        =O[𝓝[>] (0 : ℝ)] fun ε => ε ^ 2)
      ∧ (∀ i, (fun ε => B ε i - dIE ε i / dII ε i)
        =O[𝓝[>] (0 : ℝ)] fun ε => ε)
      ∧ (∀ i, (fun ε => lamU ε i - (dEE ε i - dEI ε i * dIE ε i / dII ε i))
        =O[𝓝[>] (0 : ℝ)] fun ε => ε ^ 2)
      ∧ (∀ i, (fun ε => lamL ε i - (dII ε i + dEI ε i * dIE ε i / dII ε i))
        =O[𝓝[>] (0 : ℝ)] fun ε => ε ^ 2)
      ∧ (∀ i, (fun ε => lamU ε i) =O[𝓝[>] (0 : ℝ)] fun ε => ε)
      ∧ (∀ i, (fun ε => lamL ε i) =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ))
      ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (IsUnit (simMatrix n (A ε) (B ε)).det
          ∧ localMatrix n (dEE ε) (dEI ε) (dIE ε) (dII ε)
            = simMatrix n (A ε) (B ε) * sepMatrix n (lamU ε) (lamL ε)
              * (simMatrix n (A ε) (B ε))⁻¹
          ∧ (∀ i, Module.End.HasEigenvalue
              (Matrix.mulVecLin (localMatrix n (dEE ε) (dEI ε) (dIE ε) (dII ε)))
              (lamU ε i))
          ∧ (∀ i, Module.End.HasEigenvalue
              (Matrix.mulVecLin (localMatrix n (dEE ε) (dEI ε) (dIE ε) (dII ε)))
              (lamL ε i)))

end WantedExt.Biology.HierarchicalTimescalesWanted
