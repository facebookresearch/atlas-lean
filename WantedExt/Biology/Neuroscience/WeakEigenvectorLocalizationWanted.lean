/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Weak eigenvector localization and segregated cortical timescales

In the linearised multiareal excitatory–inhibitory model `ν' = W ν + I_ext`, the similarity
transform `P = ⟦I + AB, -A; -B, I⟧` that separates the local scales
(`Domains.Biology.Neuroscience.HierarchicalTimescales`) turns the connectivity matrix into
`P⁻¹ W P = Λ + Σ`. Dropping the higher-order block `Σ_UR`, whose effect on each eigenvalue and
eigenvector is of its own order, an eigenvector `(u, v)` of the remaining matrix with
eigenvalue `λ` satisfies `(Λ_U + Σ_UL) u = λ u` and `Σ_LL u + (Λ_L + Σ_LR) v = λ v`; `Σ_UR` is
kept where the connectivity matrix itself is used.

Two small parameters govern the problem: `ε`, the ratio of the excitatory to the inhibitory
gain over membrane time constant, and `δ`, the detailed excitation–inhibition balance of the
long-range pathways. Everything here is a family indexed by `δ > 0` with `ε = O(δ)`, and the
scaled blocks `Λ̄_U = Λ_U / ε`, `Σ̄_UL = Σ_UL / (ε δ)` and `Σ̄_UR = Σ_UR / (ε² δ)` carry the
analytic data that the perturbation argument uses.

Recorded here: the two definitions of weak localization and weak orthogonality, and the
proposition that the modes split into `n` fast ones, with vanishing upper component, an
eigenvalue of exact order one and an excitatory part of order `ε`, and `n` slow ones, whose
upper components are weakly localized at the standard basis vectors and pairwise weakly
orthogonal, and whose excitatory parts inherit both properties.

Sources: S. Li and X.-J. Wang, "Hierarchical timescales in the neocortex: Mathematical
mechanism and biological insights", Proc. Natl. Acad. Sci. USA 119 (2022), e2110274119,
Eqs. 6–11, Definitions 1–2 and Propositions 2–3; SI Appendix, Proposition S1 (the error from
dropping `Σ_UR`). https://doi.org/10.1073/pnas.2110274119
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.HierarchicalTimescales
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

namespace WantedExt.Biology.Neuroscience.WeakEigenvectorLocalizationWanted

open Filter Topology Asymptotics
open scoped Matrix
open WantedExt.Biology.HierarchicalTimescalesWanted (simMatrix)

/-- **Weak localization** (Li and Wang 2022, Definition 1). A family of vectors `u` indexed by
the small parameter `δ > 0` is *weakly localized* when `u δ = a e_k + δ b + O(δ²)` entrywise
for one index `k`, a nonzero constant `a` and a constant vector `b`, where `e_k` is the `k`-th
standard basis vector. Both `a` and `b` are independent of `δ`.

Source: S. Li and X.-J. Wang, "Hierarchical timescales in the neocortex: Mathematical
mechanism and biological insights", Proc. Natl. Acad. Sci. USA 119 (2022), e2110274119,
Definition 1. https://doi.org/10.1073/pnas.2110274119 -/
def WeaklyLocalized {n : ℕ} (u : ℝ → Fin n → ℝ) : Prop :=
  ∃ (k : Fin n) (a : ℝ) (b : Fin n → ℝ), a ≠ 0 ∧ ∀ i,
    (fun δ => u δ i - ((Pi.single k a : Fin n → ℝ) i + δ * b i))
      =O[𝓝[>] (0 : ℝ)] fun δ => δ ^ 2

/-- **Weak orthogonality** (Li and Wang 2022, Definition 2). Two families of vectors `u` and
`v` indexed by the small parameter `δ > 0` are *weakly orthogonal* when their inner product is
`O(δ)`.

Source: S. Li and X.-J. Wang, "Hierarchical timescales in the neocortex: Mathematical
mechanism and biological insights", Proc. Natl. Acad. Sci. USA 119 (2022), e2110274119,
Definition 2. https://doi.org/10.1073/pnas.2110274119 -/
def WeaklyOrthogonal {n : ℕ} (u v : ℝ → Fin n → ℝ) : Prop :=
  (fun δ => ∑ i, u δ i * v δ i) =O[𝓝[>] (0 : ℝ)] fun δ => δ

/-- **Weak eigenvector localization and segregated cortical timescales** (Li and Wang 2022,
Definitions 1–2, Propositions 2–3 and Eq. 11).

Every object is a family indexed by the small balance parameter `δ > 0`; `ε` is the second
small parameter, tied to the first by `ε = O(δ)` and analytic in it, as the source's two
parameters are analytic coordinates of the model. The blocks of `Λ + Σ` are the diagonal
`Λ_U = ε Λ̄_U` and `Λ_L`, together with `Σ_UL = ε δ Σ̄_UL`, `Σ_UR = ε² δ Σ̄_UR`, `Σ_LL` and
`Σ_LR`; the connectivity matrix `W` satisfies `W P = P (Λ + Σ)`, with `Σ_UR` kept, for the
local similarity transform `P = simMatrix n A B` of the scale-separation proposition. The
two equations for `(u, v)` are the ones that remain after dropping `Σ_UR`, as the page does.

Hypotheses: `ε`, the diagonals `Λ̄_U`, `Λ_L`, `A`, `B` and the entries of `Σ̄_UL`, `Σ̄_UR`,
`Σ_LL` and `Σ_LR` are analytic at `0`; `ε = O(δ)`; `A = O(ε)` and `Σ_LR = O(ε)`; `Λ_L` is of
exact order one, its entries bounded and bounded away from `0` uniformly in `δ`; the diagonal
of `Λ̄_U` has gaps at least some `c > 0`, which is the page's uniform form of the source's
simple spectrum, the gaps of `Λ_U` itself being at least `c ε`; and `Λ_L + Σ_LR` is
diagonalizable over `ℝ`.
Analyticity makes `Σ_LL = O(1)` and `B = O(1)`, the remaining orders of the source, automatic.

First conclusion, the fast modes: there are `n` linearly independent `v k` with
`(Λ_L + Σ_LR) (v k) = λ k • v k`, which is the second equation for `u = 0`, the first one then
holding trivially, and the `λ k` are of exact order one, bounded and bounded away from `0`
uniformly in `δ`, which is what the source's `λ ∼ O(1)` asks for here.

Second conclusion, the slow modes: there are `n` solutions `(u k, v k)` of the two equations
with `λ k = O(ε)`, where each `u k` is weakly localized, is `e_k + δ u₁ k + O(δ²)` with the
first-order correction `u₁ k j = Σ̄_UL j k / (λ̄ k - λ̄ j)` of Eq. 11 evaluated at `δ = 0` for
`j ≠ k`, and the `u k` are pairwise weakly orthogonal.

Third and fourth conclusions, mapped back to the connectivity matrix: there are `n` families
of unit-length eigenvectors `(r_E, r_I)` of `W` whose eigenvalues are `O(ε)` and whose `r_E`
are weakly localized and pairwise weakly orthogonal; and for each `c > 0` there is a `C` with
`|r_E i| ≤ C |ε|` for *every* unit-length eigenvector of `W` whose eigenvalue is at least `c`
in absolute value. So each area's excitatory population carries one slow timescale of its own,
and the fast modes are invisible in excitatory activity.

Conventions: orders of matrices and vectors are entrywise, which in this fixed finite dimension
is equivalent to taking any norm, and a vector is of unit length when the sum of the squares of
its entries is `1`. The fast block is treated over `ℝ`, where `Λ_L + Σ_LR` is assumed
diagonalizable, so the fast eigenvalues and eigenvectors here are the real ones; the source
allows complex eigenvalues, whose real parts give the timescales. Two hypotheses that the model
states and Lean does not need carry a leading underscore: `0 < n`, at least one area, since for
`n = 0` every conclusion holds vacuously, and `0 < ε` near `0`, since every conclusion is an
order bound or an absolute value, which ignores the sign of `ε`.

Source: Li and Wang (2022), Definitions 1–2, Propositions 2–3 and Eq. 11; SI Appendix,
Proposition S1 for the error from dropping `Σ_UR`. -/
public theorem_wanted eigenvector_weak_localization {n : ℕ} (_hn : 0 < n)
    (ε : ℝ → ℝ) (lamUbar lamL A B : ℝ → Fin n → ℝ)
    (SULbar SURbar SLL SLR : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (W : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (_hεpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < ε δ)
    (hεδ : ε =O[𝓝[>] (0 : ℝ)] fun δ => δ)
    (hεan : AnalyticAt ℝ ε 0)
    (hlamUbar : ∀ i, AnalyticAt ℝ (fun δ => lamUbar δ i) 0)
    (hlamL : ∀ i, AnalyticAt ℝ (fun δ => lamL δ i) 0)
    (hA : ∀ i, AnalyticAt ℝ (fun δ => A δ i) 0)
    (hB : ∀ i, AnalyticAt ℝ (fun δ => B δ i) 0)
    (hSULbar : ∀ i j, AnalyticAt ℝ (fun δ => SULbar δ i j) 0)
    (hSURbar : ∀ i j, AnalyticAt ℝ (fun δ => SURbar δ i j) 0)
    (hSLL : ∀ i j, AnalyticAt ℝ (fun δ => SLL δ i j) 0)
    (hSLR : ∀ i j, AnalyticAt ℝ (fun δ => SLR δ i j) 0)
    (hAorder : ∀ i, (fun δ => A δ i) =O[𝓝[>] (0 : ℝ)] ε)
    (hSLRorder : ∀ i j, (fun δ => SLR δ i j) =O[𝓝[>] (0 : ℝ)] ε)
    (hlamLorder : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i,
      c ≤ |lamL δ i| ∧ |lamL δ i| ≤ C)
    (hgap : ∃ c : ℝ, 0 < c ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j k, j ≠ k →
      c ≤ |lamUbar δ j - lamUbar δ k|)
    (hdiagonalizable : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ),
      IsUnit Q.det ∧ (Matrix.diagonal (lamL δ) + SLR δ) * Q = Q * Matrix.diagonal w)
    (hW : ∀ δ, W δ * simMatrix n (A δ) (B δ) = simMatrix n (A δ) (B δ) *
      Matrix.fromBlocks (Matrix.diagonal (fun i => ε δ * lamUbar δ i) + (ε δ * δ) • SULbar δ)
        ((ε δ ^ 2 * δ) • SURbar δ) (SLL δ) (Matrix.diagonal (lamL δ) + SLR δ)) :
    (∃ (v : Fin n → ℝ → Fin n → ℝ) (lam : Fin n → ℝ → ℝ) (c C : ℝ), 0 < c ∧
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), LinearIndependent ℝ (fun k => v k δ) ∧ ∀ k,
          (Matrix.diagonal (lamL δ) + SLR δ) *ᵥ v k δ = lam k δ • v k δ ∧
          c ≤ |lam k δ| ∧ |lam k δ| ≤ C) ∧
    (∃ (u v : Fin n → ℝ → Fin n → ℝ) (lam : Fin n → ℝ → ℝ) (u₁ : Fin n → Fin n → ℝ),
        (∀ k, lam k =O[𝓝[>] (0 : ℝ)] ε) ∧
        (∀ k, WeaklyLocalized (u k)) ∧
        (∀ j k, j ≠ k → WeaklyOrthogonal (u j) (u k)) ∧
        (∀ k j, j ≠ k → u₁ k j = SULbar 0 j k / (lamUbar 0 k - lamUbar 0 j)) ∧
        (∀ k i, (fun δ => u k δ i - ((Pi.single k (1 : ℝ) : Fin n → ℝ) i + δ * u₁ k i))
          =O[𝓝[>] (0 : ℝ)] fun δ => δ ^ 2) ∧
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k,
          (Matrix.diagonal (fun i => ε δ * lamUbar δ i) + (ε δ * δ) • SULbar δ) *ᵥ u k δ
            = lam k δ • u k δ ∧
          SLL δ *ᵥ u k δ + (Matrix.diagonal (lamL δ) + SLR δ) *ᵥ v k δ = lam k δ • v k δ) ∧
    (∃ (rE rI : Fin n → ℝ → Fin n → ℝ) (lam : Fin n → ℝ → ℝ),
        (∀ k, lam k =O[𝓝[>] (0 : ℝ)] ε) ∧
        (∀ k, WeaklyLocalized (rE k)) ∧
        (∀ j k, j ≠ k → WeaklyOrthogonal (rE j) (rE k)) ∧
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k,
          W δ *ᵥ Sum.elim (rE k δ) (rI k δ) = lam k δ • Sum.elim (rE k δ) (rI k δ) ∧
          (∑ i, rE k δ i ^ 2) + (∑ i, rI k δ i ^ 2) = 1) ∧
    (∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (lam : ℝ) (rE rI : Fin n → ℝ),
        c ≤ |lam| → W δ *ᵥ Sum.elim rE rI = lam • Sum.elim rE rI →
        (∑ i, rE i ^ 2) + (∑ i, rI i ^ 2) = 1 → ∀ i, |rE i| ≤ C * |ε δ|)

end WantedExt.Biology.Neuroscience.WeakEigenvectorLocalizationWanted
