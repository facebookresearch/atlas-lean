/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import MathlibExt.LinearAlgebra.Matrix.MMatrix

/-!
# Small-gain criterion for Hill-type gene networks

An mRNA–protein regulatory network with additive (SUM-logic) Hill regulation,
in Lur'e form, and its small-gain criterion for global exponential stability
relative to the nonnegative orthant.
-/

@[expose] public section

namespace WantedExt.Biology.HillGeneNetworkSmallGainWanted

open Matrix

/-- Regulatory role of protein `j` on mRNA species `i`: no regulation, activation
(`+α g` term) or repression (`α - α g` term). -/
inductive GeneRegulation
  | none | activation | repression
  deriving DecidableEq

/-- Regulation matrix entry: $0$ for no regulation, $-\alpha_{ij}$ for activation and
$\alpha_{ij}$ for repression. -/
def regulationMatrix {n m : ℕ} (α : Fin n → Fin m → ℝ)
    (mode : Fin n → Fin m → GeneRegulation) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j ↦ match mode i j with
    | .none => 0
    | .activation => -α i j
    | .repression => α i j

/-- Constant offset of repressor terms on mRNA species `i`: the sum of `α i j`
over repressor inputs. -/
def repressorOffset {n m : ℕ} (α : Fin n → Fin m → ℝ)
    (mode : Fin n → Fin m → GeneRegulation) (i : Fin n) : ℝ :=
  ∑ j, match mode i j with
    | .repression => α i j
    | _ => 0

/-- Hill activation function `g p = (p / β) ^ H / (1 + (p / β) ^ H)` with
threshold `β` and coefficient `H`, via `Real.rpow`. The source domain is `p ≥ 0`. -/
noncomputable def hillActivation (β H : ℝ) (p : ℝ) : ℝ :=
  Real.rpow (p / β) H / (1 + Real.rpow (p / β) H)

/-- Sector (slope) condition for `g` on $[0, \infty)$ with constant `γ`: monotonicity
$0 \le \big(g(p+e) - g(p)\big)e$, the sector bound $\big(g(p+e) - g(p)\big)e \le \gamma e^2$
and the Lipschitz bound $\lvert g(p+e) - g(p)\rvert \le \gamma\lvert e\rvert$. -/
def IsSectorBound (g : ℝ → ℝ) (γ : ℝ) : Prop :=
  ∀ p e : ℝ, 0 ≤ p → 0 ≤ p + e →
    0 ≤ (g (p + e) - g p) * e ∧ (g (p + e) - g p) * e ≤ γ * e ^ 2 ∧
      |g (p + e) - g p| ≤ γ * |e|

/-- Closed-loop state matrix `A_c = (A, 0; D, C)` with `A = diag(-k_m)`,
`C = diag(-k_p)` and translation block `D`. -/
def closedLoopA {n m : ℕ} (k_m : Fin n → ℝ) (k_p : Fin m → ℝ)
    (D : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun i ↦ -k_m i)
    (0 : Matrix (Fin n) (Fin m) ℝ) D (Matrix.diagonal fun j ↦ -k_p j)

/-- Closed-loop input matrix `B_c = (B; 0)` stacking the regulation matrix over
a zero block. -/
def closedLoopB {n m : ℕ} (α : Fin n → Fin m → ℝ)
    (mode : Fin n → Fin m → GeneRegulation) :
    Matrix (Fin n ⊕ Fin m) (Fin m) ℝ :=
  fun s j ↦ match s with
    | .inl i => regulationMatrix α mode i j
    | .inr _ => 0

/-- Closed-loop output matrix `C_c = (0, I)` selecting protein concentrations. -/
def closedLoopC (n m : ℕ) : Matrix (Fin m) (Fin n ⊕ Fin m) ℝ :=
  fun j s ↦ match s with
    | .inl _ => 0
    | .inr j' => if j' = j then 1 else 0

/-- Constant offset vector `l`, with the repressor offsets on the mRNA block and
zeros on the protein block. -/
def closedLoopOffset {n m : ℕ} (α : Fin n → Fin m → ℝ)
    (mode : Fin n → Fin m → GeneRegulation) : Fin n ⊕ Fin m → ℝ :=
  fun s ↦ match s with
    | .inl i => repressorOffset α mode i
    | .inr _ => 0

/-- Lur'e vector field `F x = A_c x - B_c g (C_c x) + l` of the mRNA–protein
network with state `x = (m, p)`. -/
noncomputable def geneField {n m : ℕ} (k_m : Fin n → ℝ) (k_p : Fin m → ℝ)
    (α : Fin n → Fin m → ℝ) (mode : Fin n → Fin m → GeneRegulation)
    (D : Matrix (Fin m) (Fin n) ℝ) (β H : ℝ) :
    (Fin n ⊕ Fin m → ℝ) → (Fin n ⊕ Fin m → ℝ) :=
  fun x ↦ closedLoopA k_m k_p D *ᵥ x
    - closedLoopB α mode *ᵥ (fun j ↦ hillActivation β H ((closedLoopC n m *ᵥ x) j))
    + closedLoopOffset α mode

/-- Complex transfer matrix `G(s) = C_c (s I - A_c)⁻¹ B_c`. -/
noncomputable def transferMatrix {n m : ℕ} (k_m : Fin n → ℝ) (k_p : Fin m → ℝ)
    (α : Fin n → Fin m → ℝ) (mode : Fin n → Fin m → GeneRegulation)
    (D : Matrix (Fin m) (Fin n) ℝ) (s : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  (closedLoopC n m).map (algebraMap ℝ ℂ) *
    (s • (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) -
      (closedLoopA k_m k_p D).map (algebraMap ℝ ℂ))⁻¹ *
    (closedLoopB α mode).map (algebraMap ℝ ℂ)

/-- Induced Euclidean operator norm of the complex transfer matrix at `i ω`. -/
noncomputable def frequencyGain {n m : ℕ} (k_m : Fin n → ℝ) (k_p : Fin m → ℝ)
    (α : Fin n → Fin m → ℝ) (mode : Fin n → Fin m → GeneRegulation)
    (D : Matrix (Fin m) (Fin n) ℝ) (ω : ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (transferMatrix k_m k_p α mode D (Complex.I * (ω : ℂ))))‖

/-- A uniform upper bound strictly below `1 / γ`, equivalently the strict supremum
bound `sup_ω ‖G(i ω)‖₂ < 1 / γ`. -/
def HasStrictFrequencyGainBound {n m : ℕ} (k_m : Fin n → ℝ) (k_p : Fin m → ℝ)
    (α : Fin n → Fin m → ℝ) (mode : Fin n → Fin m → GeneRegulation)
    (D : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) : Prop :=
  ∃ q : ℝ, q < 1 / γ ∧ ∀ ω : ℝ, frequencyGain k_m k_p α mode D ω ≤ q

/-- A symmetric positive definite matrix `P` such that
$A_c^{\mathsf T}P + PA_c + PB_cB_c^{\mathsf T}P + \gamma^2 C_c^{\mathsf T}C_c$ is negative definite
(the strict small-gain matrix inequality). -/
def IsSmallGainCertificate {n m : ℕ} (k_m : Fin n → ℝ) (k_p : Fin m → ℝ)
    (α : Fin n → Fin m → ℝ) (mode : Fin n → Fin m → GeneRegulation)
    (D : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ)
    (P : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) : Prop :=
  P.IsSymm ∧ P.PosDef ∧
    (-((closedLoopA k_m k_p D)ᵀ * P + P * closedLoopA k_m k_p D +
      P * closedLoopB α mode * (closedLoopB α mode)ᵀ * P +
      γ ^ 2 • ((closedLoopC n m)ᵀ * closedLoopC n m))).PosDef

/-- **Small-gain criterion for global stability of Hill-type gene networks.**
With positive decay rates, nonnegative regulation and translation strengths,
`β > 0` and real Hill coefficient `H ≥ 1`, the nonnegative orthant is forward
invariant. A sector bound for the Hill function necessarily has `γ > 0`, and
`A_c` is Hurwitz. The bounded-real lemma gives the equivalence between existence
of a symmetric positive definite `P` satisfying
`A_cᵀ P + P A_c + P B_c B_cᵀ P + γ² C_cᵀ C_c ≺ 0` and
`sup_ω ‖C_c (i ω I - A_c)⁻¹ B_c‖₂ < 1 / γ`, using the induced Euclidean norm.
Hurwitz stability ensures the imaginary-axis resolvents are genuine inverses.

If either equivalent criterion holds, every nonnegative equilibrium `x⋆` is
globally exponentially stable relative to the orthant, with constants `K, c > 0`
uniform over all forward solutions, and is its only equilibrium there.
Trajectories are assumed defined and solving the ODE for every `t ≥ 0`;
this statement gives forward invariance and decay, not forward existence.

Source for the model: Y. Jin and M. Lindsey, "Stability analysis of genetic
regulatory network with additive noises", BMC Genomics 9 (Suppl. 1) (2008), S21,
Eqs. 1–6, https://doi.org/10.1186/1471-2164-9-s1-s21. The frequency-domain condition is the source's
small-gain condition (Methods, Remark 2), used here as a sufficient condition only; the
matrix-inequality form is the strict bounded-real lemma, and the source's Lemma 1 (Eqs. 8–10) states
a passivity criterion instead. -/
public theorem_wanted small_gain_criterion_hill_gene_network {n m : ℕ}
    (k_m : Fin n → ℝ) (k_p : Fin m → ℝ)
    (α : Fin n → Fin m → ℝ) (mode : Fin n → Fin m → GeneRegulation)
    (D : Matrix (Fin m) (Fin n) ℝ) (β H γ : ℝ) (xstar : Fin n ⊕ Fin m → ℝ)
    (hkm : ∀ i, 0 < k_m i) (hkp : ∀ j, 0 < k_p j)
    (hα : ∀ i j, 0 ≤ α i j) (hD : ∀ i j, 0 ≤ D i j)
    (hβ : 0 < β) (hH : 1 ≤ H)
    (hsector : IsSectorBound (hillActivation β H) γ)
    (hxstar : geneField k_m k_p α mode D β H xstar = 0)
    (hxstar_nonneg : ∀ s, 0 ≤ xstar s) :
    0 < γ ∧ (closedLoopA k_m k_p D).IsHurwitz ∧
    (∀ x : ℝ → (Fin n ⊕ Fin m → ℝ),
      (∀ t, 0 ≤ t → HasDerivAt x (geneField k_m k_p α mode D β H (x t)) t) →
      (∀ s, 0 ≤ x 0 s) → ∀ t, 0 ≤ t → ∀ s, 0 ≤ x t s) ∧
    ((∃ P, IsSmallGainCertificate k_m k_p α mode D γ P) ↔
      HasStrictFrequencyGainBound k_m k_p α mode D γ) ∧
    ((∃ P, IsSmallGainCertificate k_m k_p α mode D γ P) →
      (∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ x : ℝ → (Fin n ⊕ Fin m → ℝ),
        (∀ t, 0 ≤ t → HasDerivAt x (geneField k_m k_p α mode D β H (x t)) t) →
        (∀ s, 0 ≤ x 0 s) →
        ∀ t, 0 ≤ t → ‖x t - xstar‖ ≤ K * Real.exp (-(c * t)) * ‖x 0 - xstar‖) ∧
      ∀ y, geneField k_m k_p α mode D β H y = 0 →
        (∀ s, 0 ≤ y s) → y = xstar)

end WantedExt.Biology.HillGeneNetworkSmallGainWanted
