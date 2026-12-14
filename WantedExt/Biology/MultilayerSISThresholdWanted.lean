/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace WantedExt.Biology.MultilayerSISThresholdWanted

open Filter Topology Matrix
open scoped BigOperators

/-- Movement generators, infection rates and recovery rates, indexed by class and patch. -/
structure Params (Class Patch : Type*) where
  move : Class → Matrix Patch Patch ℝ
  beta : Class × Patch → ℝ
  recovery : Class × Patch → ℝ

/-- Admissible parameters: for every class `α`, `move α` has nonnegative off-diagonal entries and zero row sums (a continuous-time Markov generator, `move α i j` being the rate from patch `i` to patch `j`), every infection rate is positive and every recovery rate is nonnegative. -/
def Admissible {Class Patch : Type*} [Fintype Patch] (P : Params Class Patch) : Prop :=
  (∀ α i j, i ≠ j → 0 ≤ P.move α i j) ∧
  (∀ α i, ∑ j, P.move α i j = 0) ∧
  (∀ a, 0 < P.beta a) ∧ (∀ a, 0 ≤ P.recovery a)

/-- The closed box of infected fractions. -/
def box (J : Type*) : Set (J → ℝ) := {p | ∀ a, p a ∈ Set.Icc (0 : ℝ) 1}

/-- Strictly positive population counts and infected fractions in the closed box. -/
def feasible (Class Patch : Type*) : Set ((Class × Patch → ℝ) × (Class × Patch → ℝ)) :=
  {z | z.1 ∈ box (Class × Patch) ∧ ∀ a, 0 < z.2 a}

/-- The population vector field `(Qᵅ)ᵀ xᵅ`. -/
noncomputable def populationField {Class Patch : Type*} [Fintype Patch]
    (P : Params Class Patch) (x : Class × Patch → ℝ) : Class × Patch → ℝ :=
  fun a => ∑ k, P.move a.1 k a.2 * x (a.1, k)

/-- The infection matrix `B = diag(β)`: the diagonal matrix whose entry for class `α` in patch `i` is the infection rate `P.beta (α, i)`. -/
noncomputable def infectionMatrix {Class Patch : Type*} [DecidableEq Class] [DecidableEq Patch]
    (P : Params Class Patch) : Matrix (Class × Patch) (Class × Patch) ℝ := diagonal P.beta

/-- The recovery matrix `D = diag(δ)`: the diagonal matrix whose entry for class `α` in patch `i` is the recovery rate `P.recovery (α, i)`. -/
noncomputable def recoveryMatrix {Class Patch : Type*} [DecidableEq Class] [DecidableEq Patch]
    (P : Params Class Patch) : Matrix (Class × Patch) (Class × Patch) ℝ := diagonal P.recovery

/-- The mixing matrix `F(x)`: the entry in row `(α, i)` and column `(σ, j)` is `x (σ, i) / ∑ α', x (α', i)`, the share of class `σ` in the population of patch `i`, when `j = i`, and `0` otherwise; the row does not depend on the receiving class `α`. -/
noncomputable def mixingMatrix {Class Patch : Type*} [Fintype Class] [DecidableEq Patch]
    (x : Class × Patch → ℝ) : Matrix (Class × Patch) (Class × Patch) ℝ :=
  fun a b => if a.2 = b.2 then x b / (∑ α, x (α, a.2)) else 0

/-- The dispersal matrix `L(x)`: block diagonal over classes; in the block of class `α`, the diagonal entry of patch `i` is `∑_{k ≠ i} move α k i * x (α, k) / x (α, i)` and the entry in row `i`, column `j ≠ i` is `-move α j i * x (α, j) / x (α, i)`. -/
noncomputable def dispersalMatrix {Class Patch : Type*} [Fintype Patch]
    [DecidableEq Class] [DecidableEq Patch] (P : Params Class Patch)
    (x : Class × Patch → ℝ) : Matrix (Class × Patch) (Class × Patch) ℝ :=
  fun a b => if a.1 = b.1 then
    if a.2 = b.2 then ∑ k ∈ Finset.univ.erase a.2,
      P.move a.1 k a.2 * x (a.1, k) / x a
    else -P.move a.1 b.2 a.2 * x b / x a
  else 0

/-- The linear infection matrix `BF(x) - D - L(x)`. -/
noncomputable def linearMatrix {Class Patch : Type*} [Fintype Class] [Fintype Patch]
    [DecidableEq Class] [DecidableEq Patch] (P : Params Class Patch)
    (x : Class × Patch → ℝ) : Matrix (Class × Patch) (Class × Patch) ℝ :=
  infectionMatrix P * mixingMatrix x - recoveryMatrix P - dispersalMatrix P x

/-- The vector field on pairs `(p, x)` of infected fractions and population counts: `ṗ = (B F(x) - D - L(x)) p - diag(p) B F(x) p` and `ẋ = populationField P x`, where `B`, `D`, `F(x)` and `L(x)` are `infectionMatrix P`, `recoveryMatrix P`, `mixingMatrix x` and `dispersalMatrix P x`. -/
noncomputable def field {Class Patch : Type*} [Fintype Class] [Fintype Patch]
    [DecidableEq Class] [DecidableEq Patch] (P : Params Class Patch)
    (z : (Class × Patch → ℝ) × (Class × Patch → ℝ)) :
    (Class × Patch → ℝ) × (Class × Patch → ℝ) :=
  (linearMatrix P z.2 *ᵥ z.1 - diagonal z.1 *ᵥ
    ((infectionMatrix P * mixingMatrix z.2) *ᵥ z.1), populationField P z.2)

/-- The feasible states `(p, x)` whose population counts have, in every class `α`, the same total `∑ i, x (α, i) = ∑ i, π (α, i)` as `π`. -/
def massDomain {Class Patch : Type*} [Fintype Patch] (π : Class × Patch → ℝ) :
    Set ((Class × Patch → ℝ) × (Class × Patch → ℝ)) :=
  {z | z ∈ feasible Class Patch ∧ ∀ α, ∑ i, z.2 (α, i) = ∑ i, π (α, i)}

/-- The spectral abscissa is the supremum of real parts of the complex spectrum. -/
noncomputable def spectralAbscissa {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℝ) : ℝ :=
  sSup (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ)))

/-- Forward solutions are integral curves on the closed nonnegative time half-line. -/
def Solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (z : ℝ → E) : Prop := IsIntegralCurveOn z (fun _ => f) (Set.Ici 0)

/-- Lyapunov stability relative to the admissible domain of initial states. -/
def Stable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (D : Set E) (e : E) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ z : ℝ → E, Solution f z → z 0 ∈ D → dist (z 0) e < η →
    ∀ t, 0 ≤ t → dist (z t) e < ε

/-- The region of attraction within `D`, quantified over all forward solutions. -/
def basin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (D : Set E) (e : E) : Set E :=
  {s | s ∈ D ∧ ∀ z : ℝ → E, Solution f z → z 0 = s → Tendsto z atTop (𝓝 e)}

/-- Global asymptotic stability includes equilibrium, Lyapunov stability and global attraction. -/
def GloballyAsymptoticallyStable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (D : Set E) (e : E) : Prop :=
  e ∈ D ∧ f e = 0 ∧ Stable f D e ∧ basin f D e = D

/-- The threshold dichotomy with threshold `μ = spectralAbscissa A`, infection vectors placed in the state space by `state` and read back by `infected`: `state 0` is an equilibrium of `f`; it is globally asymptotically stable on `D` exactly when `μ ≤ 0`, and not Lyapunov stable on `D` when `μ > 0`; some `state p ∈ D` with every coordinate of `p` positive is an equilibrium exactly when `μ > 0`; and when `μ > 0` such an equilibrium can be chosen Lyapunov stable on `D` with basin the states `s ∈ D` with `infected s ≠ 0`. -/
def ThresholdDichotomy {J E : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (D : Set E)
    (state : (J → ℝ) → E) (infected : E → J → ℝ) (A : Matrix J J ℝ) : Prop :=
  f (state 0) = 0 ∧
  (GloballyAsymptoticallyStable f D (state 0) ↔ spectralAbscissa A ≤ 0) ∧
  (0 < spectralAbscissa A → ¬ Stable f D (state 0)) ∧
  ((∃ p : J → ℝ, (∀ a, 0 < p a) ∧ state p ∈ D ∧ f (state p) = 0) ↔
    0 < spectralAbscissa A) ∧
  (0 < spectralAbscissa A → ∃ p : J → ℝ, (∀ a, 0 < p a) ∧ state p ∈ D ∧
    f (state p) = 0 ∧ Stable f D (state p) ∧
    basin f D (state p) = {s | s ∈ D ∧ infected s ≠ 0})

/-- Directed reachability in the movement graph, allowing the empty path. -/
def Reachable {Class Patch : Type*} (P : Params Class Patch) (α : Class) (i j : Patch) : Prop :=
  Relation.ReflTransGen (fun u v => u ≠ v ∧ 0 < P.move α u v) i j

/-- A patch is in a sink strongly connected component when all reachable patches return to it. -/
def Sink {Class Patch : Type*} (P : Params Class Patch) (α : Class) (i : Patch) : Prop :=
  ∀ j, Reachable P α i j → Reachable P α j i

/-- Class-patch pairs belonging to sink components in their own movement layer. -/
abbrev SinkIndex {Class Patch : Type*} (P : Params Class Patch) :=
  {a : Class × Patch // Sink P a.1 a.2}

noncomputable instance {Class Patch : Type*} [Fintype Class] [Fintype Patch]
    (P : Params Class Patch) : Fintype (SinkIndex P) := by
  classical
  exact Fintype.ofFinite _

/-- Restriction of infected fractions to the sink nodes. -/
def restrict {Class Patch : Type*} (P : Params Class Patch) (p : Class × Patch → ℝ) :
    SinkIndex P → ℝ := fun a => p a.val

/-- The reduced infection matrix is the principal restriction of `B` to sink nodes. -/
noncomputable def reducedB {Class Patch : Type*} [DecidableEq Class] [DecidableEq Patch]
    (P : Params Class Patch) : Matrix (SinkIndex P) (SinkIndex P) ℝ :=
  (infectionMatrix P).submatrix Subtype.val Subtype.val

/-- The reduced recovery matrix is the principal restriction of `D` to sink nodes. -/
noncomputable def reducedD {Class Patch : Type*} [DecidableEq Class] [DecidableEq Patch]
    (P : Params Class Patch) : Matrix (SinkIndex P) (SinkIndex P) ℝ :=
  (recoveryMatrix P).submatrix Subtype.val Subtype.val

/-- The reduced mixing matrix uses the limiting populations and retains only sink nodes. -/
noncomputable def reducedF {Class Patch : Type*} [Fintype Class] [DecidableEq Patch]
    (P : Params Class Patch) (π : Class × Patch → ℝ) : Matrix (SinkIndex P) (SinkIndex P) ℝ :=
  (mixingMatrix π).submatrix Subtype.val Subtype.val

/-- The reduced dispersal matrix is the principal sink restriction of `L(π)`. -/
noncomputable def reducedL {Class Patch : Type*} [Fintype Patch]
    [DecidableEq Class] [DecidableEq Patch] (P : Params Class Patch) (π : Class × Patch → ℝ) :
    Matrix (SinkIndex P) (SinkIndex P) ℝ :=
  (dispersalMatrix P π).submatrix Subtype.val Subtype.val

/-- The reduced linearization `B̄ F̄* - D̄ - L̄*`. -/
noncomputable def reducedA {Class Patch : Type*} [Fintype Class] [Fintype Patch]
    [DecidableEq Class] [DecidableEq Patch] (P : Params Class Patch) (π : Class × Patch → ℝ) :
    Matrix (SinkIndex P) (SinkIndex P) ℝ :=
  reducedB P * reducedF P π - reducedD P - reducedL P π

/-- The reduced field on sink pairs at the population `π`: `p ↦ (B̄ F̄(π) - D̄ - L̄(π)) p - diag(p) B̄ F̄(π) p`, where `B̄`, `F̄(π)`, `D̄` and `L̄(π)` are `reducedB`, `reducedF`, `reducedD` and `reducedL`. -/
noncomputable def reducedField {Class Patch : Type*} [Fintype Class] [Fintype Patch]
    [DecidableEq Class] [DecidableEq Patch] (P : Params Class Patch) (π : Class × Patch → ℝ)
    (p : SinkIndex P → ℝ) : SinkIndex P → ℝ :=
  reducedA P π *ᵥ p - diagonal p *ᵥ ((reducedB P * reducedF P π) *ᵥ p)

/-- The second part of the source's Assumption 3: every sink component in every class has a patch with positive recovery. -/
def SinkRecovery {Class Patch : Type*} (P : Params Class Patch) : Prop :=
  ∀ α i, Sink P α i → ∃ j, Reachable P α i j ∧ Reachable P α j i ∧
    0 < P.recovery (α, j)

/-- Feasible initial states whose population dynamics converge to the chosen stationary `π`.
For disconnected layers this fixes the limiting masses of individual sink components. -/
def reducedDomain {Class Patch : Type*} [Fintype Class] [Fintype Patch]
    (P : Params Class Patch) (π : Class × Patch → ℝ) :
    Set ((Class × Patch → ℝ) × (Class × Patch → ℝ)) :=
  {s | s ∈ feasible Class Patch ∧
    s.2 ∈ basin (populationField P) {x | ∀ a, 0 < x a} π}

/-- The reduced state observed along a full solution, retaining every population coordinate. -/
def reducedObservation {Class Patch : Type*} (P : Params Class Patch)
    (s : (Class × Patch → ℝ) × (Class × Patch → ℝ)) :
    (SinkIndex P → ℝ) × (Class × Patch → ℝ) := (restrict P s.1, s.2)

/-- Lyapunov stability of `e` for the observed trajectories relative to `D`: for every `ε > 0` there is `η > 0` such that every forward solution `z` of `f` with `z 0 ∈ D` and `dist (observe (z 0)) e < η` has `dist (observe (z t)) e < ε` for all `t ≥ 0`. -/
def ProjectedStable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace V] (f : E → E) (D : Set E) (observe : E → V) (e : V) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ z : ℝ → E, Solution f z → z 0 ∈ D →
    dist (observe (z 0)) e < η → ∀ t, 0 ≤ t → dist (observe (z t)) e < ε

/-- The projected basin of `e` within `D`: the states `s ∈ D` such that every forward solution `z` of `f` with `z 0 = s` has its observed trajectory `observe (z t)` tending to `e` as `t → ∞`. -/
def projectedBasin {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace V] (f : E → E) (D : Set E) (observe : E → V) (e : V) : Set E :=
  {s | s ∈ D ∧ ∀ z : ℝ → E, Solution f z → z 0 = s →
    Tendsto (fun t => observe (z t)) atTop (𝓝 e)}

/-- The threshold dichotomy for the sink-restricted states of the full system at the population `π`, with `μ̄ = spectralAbscissa (reducedA P π)`, states observed through `reducedObservation P` and stability and attraction relative to `reducedDomain P π`: `π` is an equilibrium of the population field and `0` a zero of `reducedField P π`; the disease-free state `(0, π)` is Lyapunov stable and attracts all of `reducedDomain P π` exactly when `μ̄ ≤ 0`, and is not Lyapunov stable when `μ̄ > 0`; a zero of `reducedField P π` with every coordinate in `(0, 1]` exists exactly when `μ̄ > 0`; and when `μ̄ > 0` such a zero `p` can be chosen with `(p, π)` Lyapunov stable and attracting exactly the states of `reducedDomain P π` whose infected fractions are not all zero. The source (Corollary 6) states the stability claims; it does not prove that such a zero forces `μ̄ > 0`. -/
def ReducedThresholdDichotomy {Class Patch : Type*} [Fintype Class] [Fintype Patch]
    [DecidableEq Class] [DecidableEq Patch] (P : Params Class Patch)
    (π : Class × Patch → ℝ) : Prop :=
  populationField P π = 0 ∧ reducedField P π 0 = 0 ∧
  ((ProjectedStable (field P) (reducedDomain P π) (reducedObservation P) (0, π) ∧
    projectedBasin (field P) (reducedDomain P π) (reducedObservation P) (0, π) =
      reducedDomain P π) ↔ spectralAbscissa (reducedA P π) ≤ 0) ∧
  (0 < spectralAbscissa (reducedA P π) →
    ¬ ProjectedStable (field P) (reducedDomain P π) (reducedObservation P) (0, π)) ∧
  ((∃ p : SinkIndex P → ℝ, (∀ a, 0 < p a) ∧ p ∈ box (SinkIndex P) ∧
    reducedField P π p = 0) ↔ 0 < spectralAbscissa (reducedA P π)) ∧
  (0 < spectralAbscissa (reducedA P π) → ∃ p : SinkIndex P → ℝ,
    (∀ a, 0 < p a) ∧ p ∈ box (SinkIndex P) ∧ reducedField P π p = 0 ∧
    ProjectedStable (field P) (reducedDomain P π) (reducedObservation P) (p, π) ∧
    projectedBasin (field P) (reducedDomain P π) (reducedObservation P) (p, π) =
      {s | s ∈ reducedDomain P π ∧ s.1 ≠ 0})

open Classical in
/-- **Threshold dynamics of SIS with multi-layer population dispersal.** For finitely many,
nonempty classes and patches, movement generators have nonnegative off-diagonal entries and
zero row sums, infection rates are positive and recovery rates are nonnegative. Positive
initial population counts keep all fractions and mixing denominators physically defined.

Forward solutions exist, remain feasible and conserve the population mass of each class.
If every movement layer is strongly connected,
nonzero infection becomes positive in every coordinate at every positive time. At any positive
stationary population `π`, the disease-free state is an equilibrium and is globally
asymptotically stable exactly when `μ(BF(π) - D - L(π)) ≤ 0`, including equality; it is unstable
above threshold. A positive endemic equilibrium exists exactly above threshold, and is then
Lyapunov stable and attracts precisely the feasible states with nonzero infection. Stability
and attraction are relative to the conserved population mass of each class. Endemic fractions
may equal one because recovery rates may vanish. `Matrix.IsIndecomposable` expresses graph
irreducibility without a nonnegative-diagonal requirement and allows singleton layers.

For arbitrary movement layers, the population converges to a stationary vector that is
positive precisely on sink nodes, with no population remaining on transient nodes. The
sink-restricted infection field has the limiting field `reducedField`, with a residual tending
to zero. Under irreducibility of the reduced linearization and positive recovery somewhere in
each sink component of each layer, the threshold dichotomy holds for the actual trajectories
`(restrict P (z t).1, (z t).2)` of the original coupled system. These retain population-dependent
mixing and dispersal and infection inputs from transient nodes, as in the reduced model of
Corollary 5. The limiting field is used only for equilibrium equations and the residual.

Reduced stability and attraction are relative to `reducedDomain P π`, which fixes the
population limit, including the limiting masses of separate sink components. Every positive
initial population belongs to the domain for its limit `π`. The disease-free reduced state
`(0, π)` is Lyapunov stable and attracts all such full solutions exactly at nonpositive
threshold, and is unstable above threshold. Above threshold a positive endemic reduced state
is Lyapunov stable and attracts exactly the states with nonzero full initial infection
`p(0) ≠ 0`; infection initially confined to transient nodes is included. No threshold conclusion
for a reducible reduced matrix is asserted.

Sources: Vishal Abhishek and Vaibhav Srivastava, *SIS Epidemic Spreading under Multi-layer
Population Dispersal in Patchy Environments*, Proposition 1, Theorem 2 and Corollaries 5–6,
arXiv:2211.00169, https://doi.org/10.48550/arXiv.2211.00169;
IEEE Transactions on Control of Network Systems 11 (2024), 126–138,
https://doi.org/10.1109/TCNS.2023.3272839. The source does not prove the strongly connected
statements without its Section III assumption that every layer has a patch with positive
recovery rate, does not state the existence of forward solutions, and does not prove that a
positive reduced equilibrium forces a positive reduced threshold. -/
theorem_wanted threshold_dynamics {Class Patch : Type*} [Fintype Class] [Fintype Patch]
    [Nonempty Class] [Nonempty Patch] [DecidableEq Class] [DecidableEq Patch]
    (P : Params Class Patch) (hP : Admissible P) :
    (∀ s ∈ feasible Class Patch, ∃ z, z 0 = s ∧ Solution (field P) z) ∧
    (∀ z, Solution (field P) z → z 0 ∈ feasible Class Patch →
      ∀ t, 0 ≤ t → z t ∈ feasible Class Patch ∧
        ∀ α, ∑ i, (z t).2 (α, i) = ∑ i, (z 0).2 (α, i)) ∧
    ((∀ α, (P.move α).IsIndecomposable) →
      (∀ z, Solution (field P) z → z 0 ∈ feasible Class Patch → (z 0).1 ≠ 0 →
        ∀ t, 0 < t → ∀ a, 0 < (z t).1 a) ∧
      ∀ π : Class × Patch → ℝ, (∀ a, 0 < π a) → populationField P π = 0 →
        ThresholdDichotomy (field P) (massDomain π) (fun p => (p, π)) Prod.fst
          (linearMatrix P π)) ∧
    (∀ x₀ : Class × Patch → ℝ, (∀ a, 0 < x₀ a) →
      ∃ π : Class × Patch → ℝ, populationField P π = 0 ∧
        (∀ a, 0 ≤ π a ∧ (0 < π a ↔ Sink P a.1 a.2)) ∧
        (∀ α, ∑ i, π (α, i) = ∑ i, x₀ (α, i)) ∧
        Nonempty (SinkIndex P) ∧
        (∀ z, Solution (field P) z → z 0 ∈ feasible Class Patch → (z 0).2 = x₀ →
          Tendsto (fun t => (z t).2) atTop (𝓝 π) ∧
          (∀ α, Tendsto (fun t => ∑ i ∈ Finset.univ.filter (fun i => ¬ Sink P α i),
            (z t).2 (α, i)) atTop (𝓝 0)) ∧
          Tendsto (fun t => restrict P (field P (z t)).1 -
            reducedField P π (restrict P (z t).1)) atTop (𝓝 0)) ∧
        (∀ s ∈ feasible Class Patch, s.2 = x₀ → s ∈ reducedDomain P π) ∧
        ((reducedA P π).IsIndecomposable → SinkRecovery P →
          ReducedThresholdDichotomy P π))

end WantedExt.Biology.MultilayerSISThresholdWanted
