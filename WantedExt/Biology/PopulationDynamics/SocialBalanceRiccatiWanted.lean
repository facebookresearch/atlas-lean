/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Matrix Riccati models of social balance

Traag, Van Dooren and De Leenheer model reputations on a complete graph by a matrix
`X t : Matrix (Fin n) (Fin n) ℝ`, where `X t i j > 0` means that `i` regards `j` as a friend
and `X t i j < 0` as a foe, and let them evolve by one of two gossip rules: model A,
`Ẋ = X²`, in which `i` asks every `k` what `k` thinks of `j`, and model B, `Ẋ = XXᵀ`, in which
`i` asks `j` what `j` thinks of everyone and compares it with its own views. `IsSolutionA` and
`IsSolutionB` are those flows on a time interval.

A network is balanced when, after relabelling, its sign pattern splits the individuals into at
most two factions, friends within a faction and foes across: `IsBalanced` says that some
`σ : Fin n → Bool` has `X i j` positive wherever `σ i = σ j`, the diagonal included, and
negative wherever `σ i ≠ σ j`. A rank-one
`w wᵀ` with `w` nowhere zero is balanced, with the factions given by the signs of `w`
(`isBalanced_vecMulVec`).

Reputations are compared after normalising by the Frobenius norm: `normalize X` is
`X / ‖X‖_F`, with the Frobenius norm of `Mathlib.Analysis.Matrix`, and the limits below are
taken in that norm as `t` rises to the blow-up time.

## Main statements

* `isBalanced_vecMulVec`: a rank-one `w wᵀ` with `w` nowhere zero is balanced, its factions
  being the signs of `w`.
* `blowUp_and_tendsto_of_isSolutionA_normal`: part 1 of the page, model A from normal data —
  the flow reaching `t* = 1 / λ₁(0)` and blowing up there, with the normalised matrix tending
  to `u₁ u₁ᵀ`, which is balanced when `u₁` is nowhere zero.
* `exists_isSolutionA_Ici_iff_of_symmetric`: the rest of part 1, model A from symmetric data
  — a forward solution for all time exists exactly when no eigenvalue is positive.
* `tendsto_normalize_of_isSolutionA`: part 2, model A from general data — the normalised
  matrix tends to the normalisation of `u₁ v₁ᵀ`, the right and left eigenvectors of the
  dominant eigenvalue. Part 2's closing clause, that this limit is generically not balanced,
  is not stated: it quantifies over a generic set of data that the page does not name.
* `isSolutionB_skew_conserved_and_blowUp`: part 3, model B — the skew part is conserved, and a
  solution whose skew part is nonzero cannot be continued for all forward time.

Part 3's second half, that the normalised matrix tends to a symmetric rank-one limit for a
dense set of initial conditions, needs the explicit integration of the symmetric Riccati flow
that the source carries out, and a notion of the generic set it holds on; the page states it
for "a dense set of initial conditions" without naming the set, so it is left out here rather
than stated with a set of this module's choosing. The page therefore states more than these
declarations do, and stays planned until the remaining half is stated.

Source: V. A. Traag, P. Van Dooren and P. De Leenheer, "Dynamical models explaining social
balance and evolution of cooperation", PLoS ONE 8 (2013), e60063, the main text's Eqs. 1-8 and
Supporting Text S1, Theorems 1 to 3 and the model B subsection,
https://doi.org/10.1371/journal.pone.0060063.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationDynamics.SocialBalanceRiccatiWanted

open Filter Matrix Topology
open scoped Matrix Matrix.Norms.Frobenius

variable {n : ℕ}

/-- The reputation network `X` is **balanced**: the individuals split into at most two
factions, with friendship exactly within a faction.

Source: Traag, Van Dooren and De Leenheer (2013), the structure of a balanced network,
Supporting Text S1, Theorem 1. -/
def IsBalanced (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ σ : Fin n → Bool, ∀ i j, (σ i = σ j → 0 < X i j) ∧ (σ i ≠ σ j → X i j < 0)

/-- `X` normalised by its Frobenius norm, in which the source compares reputation matrices.

Source: Traag, Van Dooren and De Leenheer (2013), the normalised matrix `X/|X|_F`. -/
noncomputable def normalize (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ‖X‖⁻¹ • X

/-- A solution of model A, `Ẋ = X²`, on the interval `s`.

Source: Traag, Van Dooren and De Leenheer (2013), the main text's model A. -/
def IsSolutionA (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt X (X t * X t) t

/-- A solution of model B, `Ẋ = XXᵀ`, on the interval `s`.

Source: Traag, Van Dooren and De Leenheer (2013), the main text's model B. -/
def IsSolutionB (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt X (X t * (X t)ᵀ) t

/-- The symmetric part `(X + Xᵀ)/2` of `X`.

Source: Traag, Van Dooren and De Leenheer (2013), the decomposition `X = S + A` of Supporting
Text S1. -/
noncomputable def symPart (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 : ℝ)⁻¹ • (X + Xᵀ)

/-- The skew part `(X - Xᵀ)/2` of `X`.

Source: Traag, Van Dooren and De Leenheer (2013), the decomposition `X = S + A` of Supporting
Text S1. -/
noncomputable def skewPart (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 : ℝ)⁻¹ • (X - Xᵀ)

/-- **A nowhere-zero rank-one reputation matrix is balanced** (Traag, Van Dooren and
De Leenheer, Eq. 4 and the surrounding discussion). For `w : Fin n → ℝ` with no zero entry,
`w wᵀ` is balanced, the two factions being the indices where `w` is positive and where it is
negative.

Source: Traag, Van Dooren and De Leenheer (2013), the balance of a rank-one matrix. -/
theorem_wanted isBalanced_vecMulVec (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) :
    IsBalanced (vecMulVec w w) ∧
      ∀ i j, i ≠ j → (0 < vecMulVec w w i j ↔ (0 < w i ↔ 0 < w j))

/-- **Model A from normal data** (Traag, Van Dooren and De Leenheer, Supporting Text S1,
Theorem 2). Let `X₀` be a normal matrix whose spectrum contains
a positive real eigenvalue `lam` with eigenvector `u` of Euclidean norm one, every other real
eigenvalue being smaller and the eigenspace at `lam` being the line through `u`, which is what
makes `lam` simple for a normal matrix. Then `Ẋ = X²` has a solution from `X₀` on the whole
of `[0, t*)`, `t* = 1/lam`, and every such solution has Frobenius norm tending to infinity at
`t*` and normalised matrix tending to `u uᵀ` there; so the normalised network is balanced once
`u` has no zero entry.

Source: Traag, Van Dooren and De Leenheer (2013), Supporting Text S1, Theorem 2. -/
theorem_wanted blowUp_and_tendsto_of_isSolutionA_normal (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (u : Fin n → ℝ)
    (hnormal : X₀ * X₀ᵀ = X₀ᵀ * X₀) (hlam : 0 < lam) (hu : ∑ i, u i ^ 2 = 1)
    (heig : X₀ *ᵥ u = lam • u)
    (hdim : ∀ y : Fin n → ℝ, X₀ *ᵥ y = lam • y → ∃ c : ℝ, y = c • u)
    (hsimple : ∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 → X₀ *ᵥ v = μ • v → μ ≠ lam → μ < lam) :
    (∃ Y : ℝ → Matrix (Fin n) (Fin n) ℝ, Y 0 = X₀ ∧ IsSolutionA Y (Set.Ico 0 (1 / lam))) ∧
      (∀ X : ℝ → Matrix (Fin n) (Fin n) ℝ, X 0 = X₀ → IsSolutionA X (Set.Ico 0 (1 / lam)) →
        Tendsto (fun t => ‖X t‖) (𝓝[<] (1 / lam)) atTop ∧
          Tendsto (fun t => normalize (X t)) (𝓝[<] (1 / lam)) (𝓝 (vecMulVec u u))) ∧
      ((∀ i, u i ≠ 0) → IsBalanced (vecMulVec u u))

/-- **Blow-up of model A from symmetric data** (Traag, Van Dooren and De Leenheer, Supporting
Text S1, Theorem 2). From a symmetric initial matrix, model A has a solution for all forward
time if and only if no eigenvalue of that matrix is positive: equivalently, it blows up in
finite time exactly when the largest eigenvalue is positive.

Source: Traag, Van Dooren and De Leenheer (2013), Supporting Text S1, Theorem 2. -/
theorem_wanted exists_isSolutionA_Ici_iff_of_symmetric (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (hsym : X₀ᵀ = X₀) :
    (∃ X : ℝ → Matrix (Fin n) (Fin n) ℝ, X 0 = X₀ ∧ IsSolutionA X (Set.Ici 0)) ↔
      ∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 → X₀ *ᵥ v = μ • v → μ ≤ 0

/-- **Model A from general data** (Traag, Van Dooren and De Leenheer, Supporting Text S1,
Theorem 3). Let `X` solve `Ẋ = X²` from an initial matrix with a positive real eigenvalue
`lam` exceeding every other real eigenvalue, whose right and left eigenspaces at `lam` are the
lines through `u` and `v`, paired by `v ⬝ᵥ u = 1` as the source's `U₁` and `V₁ᵀ` are. That
pairing is the source's scaling, and it also makes `lam` simple: at a Jordan block of size at
least two the right and left eigenvectors are orthogonal. Then the normalised matrix tends to
the normalisation of `u vᵀ` as `t` rises to `1/lam`: a rank-one limit, whose two sign vectors
need not agree, so that it need not be balanced.

Source: Traag, Van Dooren and De Leenheer (2013), Supporting Text S1, Theorem 3. -/
theorem_wanted tendsto_normalize_of_isSolutionA (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (u v : Fin n → ℝ) (hlam : 0 < lam)
    (heigR : (X 0) *ᵥ u = lam • u) (heigL : v ᵥ* (X 0) = lam • v)
    (hdimR : ∀ y : Fin n → ℝ, (X 0) *ᵥ y = lam • y → ∃ c : ℝ, y = c • u)
    (hdimL : ∀ y : Fin n → ℝ, y ᵥ* (X 0) = lam • y → ∃ c : ℝ, y = c • v)
    (hpair : v ⬝ᵥ u = 1)
    (hsimple : ∀ (μ : ℝ) (y : Fin n → ℝ), y ≠ 0 → (X 0) *ᵥ y = μ • y → μ ≠ lam → μ < lam)
    (hsol : IsSolutionA X (Set.Ico 0 (1 / lam))) :
    Tendsto (fun t => normalize (X t)) (𝓝[<] (1 / lam)) (𝓝 (normalize (vecMulVec u v)))

/-- **Model B conserves the skew part and blows up** (Traag, Van Dooren and De Leenheer,
Supporting Text S1, the model B subsection, and the main text). Along a solution of
`Ẋ = XXᵀ`, the skew part is constant, since `d(X - Xᵀ)/dt = XXᵀ - XXᵀ = 0`. If the skew part
of the initial matrix is nonzero, the solution cannot be continued for all forward time:
there is none on `[0, ∞)`.

Supporting Text S1 proves its blow-up under an assumption on the data, which it then shows to
be generic; the unconditional form stated here is the main text's, and the page's.

Source: Traag, Van Dooren and De Leenheer (2013), Supporting Text S1, the model B subsection
before its genericity assumption, for the conserved skew part, and the main text's "if A₀ ≠ 0,
then X(t) always blows up in finite time". -/
theorem_wanted isSolutionB_skew_conserved_and_blowUp (X : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (hsol : IsSolutionB X (Set.Ico 0 T)) :
    (∀ t ∈ Set.Ico 0 T, skewPart (X t) = skewPart (X 0)) ∧
      (skewPart (X 0) ≠ 0 →
        ¬ ∃ Y : ℝ → Matrix (Fin n) (Fin n) ℝ, Y 0 = X 0 ∧ IsSolutionB Y (Set.Ici 0))

end WantedExt.Biology.PopulationDynamics.SocialBalanceRiccatiWanted
