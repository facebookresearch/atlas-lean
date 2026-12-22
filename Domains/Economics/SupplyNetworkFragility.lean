/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.UnitInterval

/-!
# Supply networks with specific sourcing

The supply network model of M. Elliott, B. Golub and M. V. Leduc, *Supply network formation and
fragility*, American Economic Review 112(8) (2022), 2701–2747. The locators below follow the
numbering of arXiv:2001.03853v5; the published version was not checked.

There is a finite set `I` of products, and product `i` has the continuum `{i} × [0, 1/|I|]` of
varieties (`varieties`), of total mass one. Product `i` requires the inputs `I(i) ⊆ I`, and each
variety `v` has a depth `d(v) ∈ ℕ`. A variety of positive depth has, for each required input `j`,
a finite set `PSⱼ(v)` of potential suppliers: distinct varieties of `j` of depth `d(v) - 1`. Each
potential supply relationship is operational or not, and the operational ones form the actual
suppliers `Sⱼ(v)`; a variety of depth `0` may source from every variety of `j`. A variety of depth
`0` is functional, and a variety of depth `d > 0` is functional exactly when, for each required
input `j`, some actual supplier in `Sⱼ(v)` is functional (numbering of arXiv:2001.03853v5,
§§2.1–2.3).

## Main definitions

* `Realization I`: a realized supply network on the products `I`, given by the inputs, the
  depths, the potential suppliers and the operational relationships; `Realization.WellFormed`
  says that potential suppliers have the required product and depth.
* `Realization.actualSuppliers`, `Realization.functional`: the actual suppliers and the set of
  functional varieties.
* `Realization.IsRegular m n`: complexity `m` (`|I(i)| = m`) and multisourcing `n`
  (`|PSⱼ(v)| = n`).
* `Realization.HasDepthDistribution μ`: the varieties of depth `d` have total measure `μ {d}`.
* `treeReliability m n x d` and `reliability m n x μ`: the source's one-tree computation of
  `ρ̃(x, d)` on the regular supply tree, and `ρ(x, μ) = ∑_d μ(d) ρ̃(x, d)`.
* `PropertyA h`, `PropertyC g`: the source's assumptions on gross output and gross profit.

## What is not formalized

* **The random network.** In the source, potential suppliers are independent draws among the
  varieties of the required product with depth `d(v) - 1`, and each relationship is operational
  independently with probability `x`. Its Appendix A specifies this random network only by
  properties (independent neighbourhoods for countably many varieties, independent operational
  indicators for countably many edges given the potential network, draws from an atomless
  distribution over `Vⱼ` conditioned on depth `d(v) - 1`) and does not construct it. This file
  does not construct it either: a realization of the network is taken as data.
* **The law of the suppliers.** The source fixes only the total measure `μ(d)` of the varieties of
  each depth, over all products. When a product has no varieties of depth `d - 1`, drawing its
  suppliers conditioned on that depth is undefined. Since no law is defined here, no hypothesis
  is added for this case.
* **Aggregate output and profits.** Properties A and C are stated as conditions on the functions
  `h` and `g`; the aggregate output `Y(V')` and the firms' profits, which the source identifies
  with `h(ρ(x, μ))` and `g(r)`, are not defined here.
* **Symmetry.** The source asserts that, by symmetry of the supply tree, the probability that a
  variety of depth `d` is functional depends only on `x` and `d` (§3). This is not proved here,
  and no theorem relates `treeReliability` to the continuum network.

## References

* M. Elliott, B. Golub and M. V. Leduc, *Supply network formation and fragility*, American
  Economic Review 112(8) (2022), 2701–2747, doi:10.1257/aer.20210220; numbering of
  arXiv:2001.03853v5: §§2.1–2.3, §3 (regular networks, `ρ̃` and equation (1)), §3.1.1
  (equation (2)), §4 (Properties A and C) and Appendix A.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Domains.Economics.SupplyNetworkFragility

variable (ι : Type*) [Fintype ι]

/-- The varieties: the pairs `(i, f)` with `f ∈ [0, 1/|I|]`, so that product `i` has the
continuum `Vᵢ = {i} × [0, 1/|I|]` of varieties and the varieties have total mass one. -/
def varieties : Set (ι × ℝ) :=
  {v | v.2 ∈ Icc 0 (1 / (Fintype.card ι : ℝ))}

/-- A realized supply network on the products `I`: the required inputs `I(i)` of each product,
the depth `d(v)` of each variety, the finite set `PSⱼ(v)` of potential suppliers of the input `j`
for the variety `v`, and which supply relationships `(v, w)` are operational. Only the values at
varieties (`varieties`) matter. -/
structure Realization where
  /-- The required inputs `I(i)` of the product `i`. -/
  inputs : ι → Finset ι
  /-- The depth `d(v)` of the variety `v`. -/
  depth : ι × ℝ → ℕ
  /-- The potential suppliers `PSⱼ(v)` of the input `j` for the variety `v`. -/
  potential : ι × ℝ → ι → Finset (ι × ℝ)
  /-- Whether the supply relationship from `v` to its potential supplier `w` is operational. -/
  operational : ι × ℝ → ι × ℝ → Prop

namespace Realization

variable {ι}

/-- The potential suppliers have the required product and depth: for every variety `v` of
positive depth and every required input `j ∈ I(i)`, each `w ∈ PSⱼ(v)` is a variety of product `j`
with depth `d(v) - 1`. (Potential suppliers are distinct, as elements of a finite set.) -/
def WellFormed (N : Realization ι) : Prop :=
  ∀ v ∈ varieties ι, 0 < N.depth v → ∀ j ∈ N.inputs v.1, ∀ w ∈ N.potential v j,
    w ∈ varieties ι ∧ w.1 = j ∧ N.depth w = N.depth v - 1

/-- The actual suppliers `Sⱼ(v)` of the input `j` for the variety `v`: every variety of product
`j` when `v` has depth `0`, and otherwise the potential suppliers `w ∈ PSⱼ(v)` whose relationship
with `v` is operational. -/
def actualSuppliers (N : Realization ι) (v : ι × ℝ) (j : ι) : Set (ι × ℝ) :=
  if N.depth v = 0 then {w | w ∈ varieties ι ∧ w.1 = j}
  else {w | w ∈ N.potential v j ∧ N.operational v w}

/-- The functional varieties of depth `d`, by induction on `d`: every variety of depth `0`, and a
variety `v` of depth `d + 1` when, for each required input `j ∈ I(i)`, some actual supplier in
`Sⱼ(v)` is a functional variety of depth `d`. -/
def functionalOfDepth (N : Realization ι) : ℕ → Set (ι × ℝ)
  | 0 => {v | v ∈ varieties ι ∧ N.depth v = 0}
  | d + 1 => {v | v ∈ varieties ι ∧ N.depth v = d + 1 ∧
      ∀ j ∈ N.inputs v.1, ∃ w ∈ N.actualSuppliers v j, w ∈ N.functionalOfDepth d}

/-- The functional varieties: a variety of depth `0` is functional, and a variety `v` of depth
`d > 0` is functional exactly when, for each required input `j`, some actual supplier in `Sⱼ(v)` is
functional (`functionalOfDepth`). -/
def functional (N : Realization ι) : Set (ι × ℝ) :=
  {v | v ∈ N.functionalOfDepth (N.depth v)}

/-- **Regular supply network** with complexity `m` and multisourcing `n`: every product requires
`m` inputs, and every variety of positive depth has `n` potential suppliers of each required
input. -/
def IsRegular (N : Realization ι) (m n : ℕ) : Prop :=
  (∀ i, (N.inputs i).card = m) ∧
    ∀ v ∈ varieties ι, 0 < N.depth v → ∀ j ∈ N.inputs v.1, (N.potential v j).card = n

/-- The depths are distributed according to the probability measure `μ` on `ℕ`: for every `d`,
the varieties of depth `d` have total Lebesgue measure `μ {d}`, summed over the products. -/
def HasDepthDistribution (N : Realization ι) (μ : Measure ℕ) : Prop :=
  ∀ d : ℕ, ∑ i, volume {f : ℝ | f ∈ Icc 0 (1 / (Fintype.card ι : ℝ)) ∧ N.depth (i, f) = d} = μ {d}

end Realization

/-! ### The one-tree computation of reliability -/

/-- The regular supply tree with complexity `m` and multisourcing `n`: a node is the list of
the steps `(a, b)` from the root, where `a` is the required input and `b` the potential supplier
chosen at each step. A sample `ω` records, for every node other than the root, whether the link
from its parent to it is operational. -/
abbrev TreeSample (m n : ℕ) : Type := List (Fin m × Fin n) → Bool

/-- The law of the links of the supply tree: every link is operational independently with
probability `x`. -/
noncomputable def treeLinkLaw (m n : ℕ) (x : unitInterval) : Measure (TreeSample m n) :=
  Measure.infinitePi fun _ =>
    ProbabilityTheory.bernoulliMeasure true false x

/-- A node `p` of the supply tree with `k` levels below it is functional in the sample `ω`: always
when `k = 0`, and when `k > 0` if, for every required input `a`, some potential supplier `b` has an
operational link `(a, b) :: p` to a functional node with `k - 1` levels below it. -/
def TreeFunctional {m n : ℕ} (ω : TreeSample m n) : ℕ → List (Fin m × Fin n) → Prop
  | 0, _ => True
  | k + 1, p => ∀ a : Fin m, ∃ b : Fin n,
      ω ((a, b) :: p) = true ∧ TreeFunctional ω k ((a, b) :: p)

/-- `ρ̃(x, d)` computed on one supply tree: the probability that the root of the regular supply
tree with complexity `m`, multisourcing `n` and depth `d` is functional when every link is
operational independently with probability `x` (`treeLinkLaw`).

This is the source's own one-tree computation. Its Appendix A (numbering of arXiv:2001.03853v5)
says that, since any countable set of edges is independent, marginal probabilities such as the
reliability of a variety can be computed "as we would if there [were] only one tree", and its §3
asserts that, by symmetry of the supply tree, the probability that a variety of depth `d` is
functional depends only on `x` and `d`. Neither claim is proved here, and no theorem relates
`treeReliability` to the continuum network. -/
noncomputable def treeReliability (m n : ℕ) (x : unitInterval) (d : ℕ) : ℝ≥0∞ :=
  treeLinkLaw m n x {ω | TreeFunctional ω d []}

/-- The reliability `ρ(x, μ) = ∑_d μ(d) ρ̃(x, d)` of the source's equation (1) (numbering of
arXiv:2001.03853v5, §3), with `ρ̃(x, d)` the one-tree computation `treeReliability m n x d`. -/
noncomputable def reliability (m n : ℕ) (x : unitInterval) (μ : Measure ℕ) : ℝ≥0∞ :=
  ∑' d, μ {d} * treeReliability m n x d

/-- Varieties of depth `0` are functional: the one-tree computation gives `ρ̃(x, 0) = 1`. -/
theorem treeReliability_zero (m n : ℕ) (x : unitInterval) : treeReliability m n x 0 = 1 := by
  simp [treeReliability, TreeFunctional, treeLinkLaw]

/-! ### Properties A and C -/

/-- **Property A** (numbering of arXiv:2001.03853v5, §4) on the gross output `h` as a function of
reliability: `h` is strictly increasing and concave on `[0, 1]`, has a bounded and continuous
derivative on `[0, 1]` (one-sided at the endpoints), and `h 0 = 0`. -/
def PropertyA (h : ℝ → ℝ) : Prop :=
  StrictMonoOn h (Icc 0 1) ∧ ConcaveOn ℝ (Icc 0 1) h ∧
    (∃ h' : ℝ → ℝ, ContinuousOn h' (Icc 0 1) ∧ BddAbove (abs ∘ h' '' Icc 0 1) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt h (h' r) (Icc 0 1) r) ∧
    h 0 = 0

/-- **Property C** (numbering of arXiv:2001.03853v5, §4) on the gross profit `g` of a functional
firm as a function of reliability: `g` is nonnegative and decreasing (non-increasing) on `[0, 1]`,
and continuously differentiable on `[0, 1]` (one-sided derivatives at the endpoints). -/
def PropertyC (g : ℝ → ℝ) : Prop :=
  (∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ g r) ∧ AntitoneOn g (Icc 0 1) ∧
    ∃ g' : ℝ → ℝ, ContinuousOn g' (Icc 0 1) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' r) (Icc 0 1) r

end Domains.Economics.SupplyNetworkFragility
