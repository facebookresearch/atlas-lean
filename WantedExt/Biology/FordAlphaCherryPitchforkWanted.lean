/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount

/-!
# Joint limit law of cherries and pitchforks under Ford's alpha model

The strong law and central limit theorem for the joint cherry/pitchfork counts
(`ford_alpha_joint_limit_law`), and the ratio, pitchfork-density, variance and
covariance-sign corollaries, each stated on its own. Trees are planar trees
`PlaneTree ℕ` with natural-number leaf labels; the root edge above the root is implicit.
-/

@[expose] public section

namespace WantedExt.Biology.FordAlphaCherryPitchforkWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)

/-- Number of cherries: internal nodes with exactly two leaves below, i.e. nodes
whose two children are both leaves. Every two-leaf fringe subtree is counted
once, including cherries contained in pitchforks. -/
def cherryCount : PlaneTree ℕ → ℕ
  | .leaf _ => 0
  | .node (.leaf _) (.leaf _) => 1
  | .node l r => cherryCount l + cherryCount r

/-- Number of pitchforks: internal nodes with exactly three leaves below, i.e.
fringe subtrees with exactly three leaves. -/
def pitchforkCount : PlaneTree ℕ → ℕ
  | .leaf _ => 0
  | .node l r =>
      (if Multiset.card (PlaneTree.node l r).leaves = 3 then 1 else 0) + pitchforkCount l +
        pitchforkCount r

/-- Edge positions: the root edge, or the edge to the child at a path from the
root (`false` steps left, `true` steps right). Genuine descendant edges have
nonempty paths. -/
inductive EdgePos where
  | root : EdgePos
  | down : List Bool → EdgePos

/-- The subtree at a path from the root, or `none` if the path leaves the tree. -/
def childAt : PlaneTree ℕ → List Bool → Option (PlaneTree ℕ)
  | T, [] => some T
  | .leaf _, _ :: _ => none
  | .node l _, false :: rest => childAt l rest
  | .node _ r, true :: rest => childAt r rest

/-- All edge positions strictly below a path prefix, in deterministic
depth-first order: the left edge, the edges of the left subtree, the right
edge, then the edges of the right subtree. -/
def allEdgesAux : List Bool → PlaneTree ℕ → List EdgePos
  | _, .leaf _ => []
  | p, .node l r =>
      (.down (p ++ [false]) :: allEdgesAux (p ++ [false]) l) ++
        (.down (p ++ [true]) :: allEdgesAux (p ++ [true]) r)

/-- All edge positions of a tree: the root edge first, then the descendant edges
in depth-first order. A tree with `m` leaves has `2 * m - 1` edges. -/
def allEdges (T : PlaneTree ℕ) : List EdgePos := .root :: allEdgesAux [] T

/-- Whether an edge position is pendant (incident with a leaf). The root edge
is internal, and positions outside the tree read as internal. -/
def isPendant (T : PlaneTree ℕ) : EdgePos → Bool
  | .root => false
  | .down p => match childAt T p with
    | some (.leaf _) => true
    | _ => false

/-- Ford selection weight of an edge: `1 - α` for pendant edges, `α` otherwise. -/
def edgeWeight (pend : Bool) (α : ℝ) : ℝ := if pend then 1 - α else α

/-- First edge whose cumulative weight strictly exceeds the threshold `t`,
scanning from accumulated weight `c`. Returns the last edge when the threshold
is never exceeded (in particular on the null uniform event `u = 1`), and the
root edge for the empty list. -/
noncomputable def selectFrom : List (ℝ × EdgePos) → ℝ → ℝ → EdgePos
  | [], _, _ => .root
  | [(_, e)], _, _ => e
  | (w, e) :: rest, c, t => if c + w > t then e else selectFrom rest (c + w) t

/-- Ford edge selection in `T`: the first edge in `allEdges` order whose
cumulative weight exceeds `u * (m - α)`, where `m` is the leaf count. For
uniform `u ∈ [0, 1]`, each pendant edge is chosen with probability
`(1 - α) / (m - α)` and each internal edge with probability `α / (m - α)`:
a tree with `m` leaves has `m` pendant and `m - 1` internal edges (the root
edge counts as internal), so the total weight is `m - α`. -/
noncomputable def selectEdge (T : PlaneTree ℕ) (α u : ℝ) : EdgePos :=
  let tot := (Multiset.card T.leaves : ℝ) - α
  selectFrom ((allEdges T).map (fun e => (edgeWeight (isPendant T e) α, e))) 0 (u * tot)

/-- Bifurcate the edge to the child at path `p` and attach the new leaf `lab`
at its midpoint: the child `c` is replaced by an internal node with children
`c` and the new leaf. Invalid paths leave the tree unchanged. -/
def attachDown : PlaneTree ℕ → List Bool → ℕ → PlaneTree ℕ
  | .leaf l, _, _ => .leaf l
  | .node l r, [], _ => .node l r
  | .node l r, false :: rest, lab =>
      match rest with
      | [] => .node (.node l (.leaf lab)) r
      | _ :: _ => .node (attachDown l rest lab) r
  | .node l r, true :: rest, lab =>
      match rest with
      | [] => .node l (.node r (.leaf lab))
      | _ :: _ => .node l (attachDown r rest lab)

/-- Bifurcate edge `e` at its midpoint and attach the new leaf `lab` there.
Bifurcating the root edge plants a new root above the old tree. -/
def attach (T : PlaneTree ℕ) : EdgePos → ℕ → PlaneTree ℕ
  | .root, lab => .node T (.leaf lab)
  | .down p, lab => attachDown T p lab

/-- The initial two-leaf tree `T₂`: one cherry with leaves `1` and `2`. -/
def initTree : PlaneTree ℕ := .node (.leaf 1) (.leaf 2)

/-- Ford's alpha-model tree with `k + 2` leaves, driven by noise `U`: from
`T₂`, each step bifurcates the Ford-selected edge (using the fresh uniform
`U (k + 2)`) and attaches the next leaf. Successive steps use distinct noise
coordinates, hence independent uniforms under `iIndepFun`. -/
noncomputable def fordTreeAux {Ω : Type*} (α : ℝ) (U : ℕ → Ω → unitInterval) :
    ℕ → Ω → PlaneTree ℕ
  | 0, _ => initTree
  | k + 1, ω =>
      attach (fordTreeAux α U k ω)
        (selectEdge (fordTreeAux α U k ω) α (U (k + 2) ω : ℝ)) (k + 3)

/-- Ford's alpha-model tree sequence: `Tₙ` has `n` leaves for `n ≥ 2` and
equals `T₂` below two leaves; finitely many terms do not affect the limits.
The source labels leaves by a random permutation; labels do not affect cherry
or pitchfork counts, so fixed labels give the same joint count law. -/
noncomputable def fordTree {Ω : Type*} (α : ℝ) (U : ℕ → Ω → unitInterval) :
    ℕ → Ω → PlaneTree ℕ
  | 0, _ => initTree
  | 1, _ => initTree
  | n + 2, ω => fordTreeAux α U n ω

/-- A pair `(a, c)` as a vector in `EuclideanSpace ℝ (Fin 2)`: index `0` is the
pitchfork coordinate, index `1` the cherry coordinate. -/
noncomputable def pairVec (a c : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, c]

/-- The joint count vector `(Aₙ, Cₙ)`: pitchforks at index `0`, cherries at
index `1`. -/
noncomputable def jointCounts {Ω : Type*} (α : ℝ) (U : ℕ → Ω → unitInterval)
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
  pairVec (pitchforkCount (fordTree α U n ω) : ℝ)
    (cherryCount (fordTree α U n ω) : ℝ)

/-- Almost-sure limit of `Aₙ / n`: `(1 - α) / (2 * (3 - 2 * α))`. -/
noncomputable def fordNu (α : ℝ) : ℝ := (1 - α) / (2 * (3 - 2 * α))

/-- Almost-sure limit of `Cₙ / n`: `(1 - α) / (3 - 2 * α)`. -/
noncomputable def fordMu (α : ℝ) : ℝ := (1 - α) / (3 - 2 * α)

/-- Almost-sure limit of `(Aₙ, Cₙ) / n`: `(ν, μ)`. -/
noncomputable def fordMean (α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pairVec (fordNu α) (fordMu α)

/-- Limiting variance `τ²` of `Aₙ / √n`: the `(0, 0)` entry of the covariance. -/
noncomputable def fordTauSq (α : ℝ) : ℝ :=
  (1 - α) / ((3 - 2 * α) ^ 2 * (5 - 4 * α)) *
    ((-24 * α ^ 3 + 96 * α ^ 2 - 135 * α + 69) / (4 * (7 - 4 * α)))

/-- Limiting covariance `ρ` of `(Aₙ, Cₙ) / √n`: the off-diagonal entry. -/
noncomputable def fordRho (α : ℝ) : ℝ :=
  (1 - α) / ((3 - 2 * α) ^ 2 * (5 - 4 * α)) * (-(2 - α) * (1 - 2 * α) / 2)

/-- Limiting variance `σ²` of `Cₙ / √n`: the `(1, 1)` entry of the covariance. -/
noncomputable def fordSigSq (α : ℝ) : ℝ :=
  (1 - α) / ((3 - 2 * α) ^ 2 * (5 - 4 * α)) * (2 - α)

/-- Limiting covariance matrix `S` of `((Aₙ, Cₙ) - n * (ν, μ)) / √n`. -/
noncomputable def fordCov (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![fordTauSq α, fordRho α; fordRho α, fordSigSq α]

/-- **Joint limit law of cherries and pitchforks under Ford's alpha model.**
For every `α ∈ [0, 1]`, with `(Aₙ, Cₙ)` the pitchfork and cherry counts of the
Ford tree `Tₙ` built from i.i.d. uniform noise: `(Aₙ, Cₙ) / n → (ν, μ)` almost
surely, and `((Aₙ, Cₙ) - n * (ν, μ)) / √n` converges in distribution to the
centred bivariate normal with covariance `S`. The cases `α = 0`, `α = 1 / 2` and
`α = 1` are the Yule, uniform (PDA) and comb models.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Theorems 3.1, 3.2 and 3.4 (Section 3). -/
theorem_wanted ford_alpha_joint_limit_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → unitInterval)
    (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ((n : ℝ))⁻¹ • jointCounts α U n ω) atTop
      (𝓝 (fordMean α))) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ •
        (jointCounts α U n ω - ((n : ℝ) • fordMean α)))
      atTop id (fun _ => P) (multivariateGaussian 0 (fordCov α))

/-- **Ratio of pitchforks to cherries under Ford's alpha model.** For `0 ≤ α < 1`,
with `Aₙ` and `Cₙ` the pitchfork and cherry counts of the Ford tree `Tₙ` built from
i.i.d. uniform noise, `Aₙ / Cₙ → 1 / 2` almost surely.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Corollary 3.3 (i). -/
theorem_wanted ford_alpha_pitchfork_cherry_ratio {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → unitInterval)
    (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (α < 1 →
      ∀ᵐ ω ∂P, Tendsto
        (fun n : ℕ => (pitchforkCount (fordTree α U n ω) : ℝ) /
          (cherryCount (fordTree α U n ω) : ℝ))
        atTop (𝓝 (1 / 2 : ℝ)))

/-- **Pitchfork density under Ford's alpha model.** For `α ∈ [0, 1]`, with `Aₙ` the
pitchfork count of the Ford tree `Tₙ` built from i.i.d. uniform noise, `Aₙ / n → ν`
almost surely, where `ν = (1 - α) / (2 * (3 - 2 * α))` decreases strictly on `[0, 1]`
from `1 / 6` (Yule) to `0` (comb).

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Corollary 3.3 (ii). -/
theorem_wanted ford_alpha_pitchfork_density {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → unitInterval)
    (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ((∀ᵐ ω ∂P, Tendsto
        (fun n : ℕ => (pitchforkCount (fordTree α U n ω) : ℝ) / (n : ℝ))
        atTop (𝓝 (fordNu α))) ∧
      StrictAntiOn fordNu (Set.Icc (0 : ℝ) 1) ∧ fordNu 0 = 1 / 6 ∧ fordNu 1 = 0)

/-- **Limiting pitchfork variance under Ford's alpha model.** The limiting variance
`τ²` of `Aₙ / √n` decreases strictly on `[0, 1]` from `23 / 420` to `0`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Corollary 3.3 (iii). -/
theorem_wanted ford_alpha_pitchfork_variance_strictAnti :
    (StrictAntiOn fordTauSq (Set.Icc (0 : ℝ) 1) ∧ fordTauSq 0 = 23 / 420 ∧
      fordTauSq 1 = 0)

/-- **Sign of the limiting cherry–pitchfork covariance under Ford's alpha model.** The
limiting covariance `ρ` of `(Aₙ, Cₙ) / √n` is negative for `0 ≤ α < 1 / 2`, zero at
`α = 1 / 2` (asymptotic independence under the uniform model), positive for
`1 / 2 < α < 1`, and the limiting covariance matrix `S` is zero at `α = 1`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Corollary 3.3 (v). -/
theorem_wanted ford_alpha_cov_sign :
    ((∀ a : ℝ, 0 ≤ a → a < 1 / 2 → fordRho a < 0) ∧ fordRho (1 / 2) = 0 ∧
      (∀ a : ℝ, 1 / 2 < a → a < 1 → 0 < fordRho a) ∧ fordCov 1 = 0)

end WantedExt.Biology.FordAlphaCherryPitchforkWanted
