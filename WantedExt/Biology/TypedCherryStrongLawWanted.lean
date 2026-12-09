/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Tree.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Logic.Relation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

/-!
# Typed cherries and pendants in two-type ERM trees

A two-type equal-rates-Markov (ERM) tree grows from a single leaf: at each step a leaf is chosen
uniformly at random and becomes a branch point, of its own type, carrying two new leaves whose
types are drawn from the propagation probabilities of that type. This module builds the trees
from a noise sequence, counts their typed cherries and pendants, and states the results of
Popovic and Rivas on them: the exact mean number of leaves of the first type, the strong law for
the vector of cherry and pendant counts, its Gaussian fluctuations, and the recovery of the
propagation probabilities from cherry proportions.

## Main definitions

* `typedERMTree q i₀ W n`: the two-type ERM tree with `n` leaves grown from a leaf of type `i₀`
  with propagation probabilities `q`, using the noise `W`.
* `cherryCount T i s`, `pendantCount T i j`: the numbers of cherries and pendants of each type.
* `countVector T`, `countLimit q`: the vector of these counts and its almost-sure limit per leaf.
* `CherriesCommunicate q`: the condition (∗) of the source.

## Implementation notes

Types are elements of `Fin 2`: the type `0` is the source's type 1 and the type `1` its type 2.
The propagation probability `q i s` is the source's `q_i^{j₁j₂}` for the unordered pair
`s = s(j₁, j₂)` of children types. Trees are Mathlib's `BinaryTree (Fin 2)`, with the type
stored at every node; a leaf is a node `node j nil nil` with two empty subtrees. New leaves are
placed with the smaller type on the left, which is immaterial for the counts. The count vector is
indexed by `(Fin 2 × Sym2 (Fin 2)) ⊕ (Fin 2 × Fin 2)`: `Sum.inl (i, s)` is the cherry type
`(i, s)` and `Sum.inr (i, j)` the pendant type `(i, j)`.

For independent noise uniform on `[0, 1] × [0, 1]`, the leaf that `typedERMTree` chooses at each
step is uniform among the current leaves, and the types of the two new leaves have the law `q i`
of the chosen leaf's type `i`. In `countLimit`, `c₁` and `c₂` are the mean numbers of children of
type `0` of a branch point of type `0` and of type `1`. As stated on all six cherry types,
condition (∗) holds exactly when all six propagation probabilities are positive (an example below
checks this); the source's Remark 2.7 relaxes it to the cherry types that can appear, which
`CherriesCommunicate` does not do.

## References

* L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*, Journal
  of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6; not
  read for this pull request.
* L. Popovic and M. Rivas, *Topology and inference for multi-type Yule trees*,
  arXiv:1409.2957 (2014), the version read, whose numbering the locators of this module follow,
  Section 2: the model (p. 4, with Figure 1 for cherries and pendants), Lemma 2.1 (p. 5),
  Theorem 2.6 and Remark 2.7 (p. 11), Theorem 2.9 (p. 13) and Corollary 2.11 (p. 15).
-/

@[expose] public section

namespace WantedExt.Biology.TypedCherryStrongLawWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- **Leaf types of a typed binary tree.** The list of the types of the leaves of a binary tree
whose nodes carry types, read from left to right. A leaf is a node with no children, and its type
is the type stored at it.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Section 2, p. 4. -/
def leafTypes : BinaryTree (Fin 2) → List (Fin 2)
  | .nil => []
  | .node j .nil .nil => [j]
  | .node _ l r => leafTypes l ++ leafTypes r

/-- **Branching at a leaf.** The tree obtained from a typed binary tree by turning its leaf at
position `k`, counting the leaves from left to right from `0`, into a branch point of the same
type carrying two new leaves, of type `a` on the left and of type `b` on the right. A tree with at
most `k` leaves is unchanged.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Section 2, p. 4. -/
def branchAt : BinaryTree (Fin 2) → ℕ → Fin 2 → Fin 2 → BinaryTree (Fin 2)
  | .nil, _, _, _ => .nil
  | .node i .nil .nil, 0, a, b => .node i (.node a .nil .nil) (.node b .nil .nil)
  | .node i .nil .nil, _ + 1, _, _ => .node i .nil .nil
  | .node i l r, k, a, b =>
      if k < (leafTypes l).length then .node i (branchAt l k a b) r
      else .node i l (branchAt r (k - (leafTypes l).length) a b)

/-- **Two-type ERM tree from noise.** The tree with `n` leaves of the two-type equal-rates-Markov
model with propagation probabilities `q`, started from a single leaf of type `i₀` and built from a
sequence `W` of noise points in the square `[0, 1] × [0, 1]`; the propagation probability
`q i s` is the probability that a leaf of type `i` receives two new leaves whose types form the
unordered pair `s`. For `n ≥ 1`, write `(u, v)` for the noise point `W n`. The tree with `n + 1`
leaves is obtained from the tree with `n` leaves by turning its leaf at position
`min ⌊u n⌋ (n - 1)`, counting from the left from `0`, into a branch point of the leaf's type `i`
with two new leaves: both of type `0` if `v` is less than the probability that a leaf of type `i`
receives two leaves of type `0`; one of each type, the leaf of type `0` on the left, if `v` is at
least that probability but less than its sum with the probability of one leaf of each type; and
both of type `1` otherwise. For `n = 0` the tree is the initial leaf.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Section 2, p. 4. -/
noncomputable def typedERMTree {Ω : Type*} (q : Fin 2 → Sym2 (Fin 2) → ℝ) (i₀ : Fin 2)
    (W : ℕ → Ω → unitInterval × unitInterval) : ℕ → Ω → BinaryTree (Fin 2)
  | 0, _ => .node i₀ .nil .nil
  | 1, _ => .node i₀ .nil .nil
  | n + 2, ω =>
      let T := typedERMTree q i₀ W (n + 1) ω
      let m := (leafTypes T).length
      let k := min ⌊((W (n + 1) ω).1 : ℝ) * m⌋₊ (m - 1)
      let i := (leafTypes T).getD k 0
      let v : ℝ := (W (n + 1) ω).2
      if v < q i s(0, 0) then branchAt T k 0 0
      else if v < q i s(0, 0) + q i s(0, 1) then branchAt T k 0 1
      else branchAt T k 1 1

/-- **Typed cherry count.** The number of cherries of type `(i, s)` in `T`: branch points of
type `i` whose two children are leaves whose types form the unordered pair `s`.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Section 2, p. 4 (Figure 1) and Section 2.1. -/
def cherryCount : BinaryTree (Fin 2) → Fin 2 → Sym2 (Fin 2) → ℕ
  | .node k (.node a .nil .nil) (.node b .nil .nil), i, s =>
      if k = i ∧ s(a, b) = s then 1 else 0
  | .node _ l r, i, s => cherryCount l i s + cherryCount r i s
  | .nil, _, _ => 0

/-- **Typed pendant count.** The number of pendants of type `(i, j)` in `T`: leaves of type `j`
that are not in a cherry, that is, whose sibling is not a leaf, and whose parent has type `i`.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Section 2, p. 4 (Figure 1) and Section 2.3, p. 11. -/
def pendantCount : BinaryTree (Fin 2) → Fin 2 → Fin 2 → ℕ
  | .node _ (.node _ .nil .nil) (.node _ .nil .nil), _, _ => 0
  | .node k (.node a .nil .nil) r, i, j =>
      (if k = i ∧ a = j then 1 else 0) + pendantCount r i j
  | .node k l (.node b .nil .nil), i, j =>
      pendantCount l i j + (if k = i ∧ b = j then 1 else 0)
  | .node _ l r, i, j => pendantCount l i j + pendantCount r i j
  | .nil, _, _ => 0

/-- **Vector of typed cherry and pendant counts.** The vector `X` of the numbers of cherries of
each of the six cherry types and of pendants of each of the four pendant types of a typed binary
tree. Its coordinates are indexed by the cherry types, the pairs `(i, s)` of a branch-point type
`i` and an unordered pair `s` of leaf types, and by the pendant types, the pairs `(i, j)` of a
parent type `i` and a leaf type `j`.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Section 2.3, p. 11. -/
noncomputable def countVector (T : BinaryTree (Fin 2)) :
    EuclideanSpace ℝ ((Fin 2 × Sym2 (Fin 2)) ⊕ (Fin 2 × Fin 2)) :=
  WithLp.toLp 2 (Sum.elim (fun c => (cherryCount T c.1 c.2 : ℝ))
    (fun p => (pendantCount T p.1 p.2 : ℝ)))

/-- **Limit of the typed counts per leaf.** For propagation probabilities `q`, write `qᵢ(s)` for
the probability that a leaf of type `i` receives two new leaves whose types form the unordered
pair `s`, and `qᵢ(00)` and `qᵢ(01)` when `s` consists of two types `0`, respectively of the types
`0` and `1`. With `c₁ = 2 q₀(00) + q₀(01)`, `c₂ = 2 q₁(00) + q₁(01)` and `D = 2 - c₁ + c₂`, this
is the vector `v₁` whose coordinate for cherries of type `(0, s)` is `q₀(s) c₂ / (3 D)`, for
cherries of type `(1, s)` is `q₁(s) (2 - c₁) / (3 D)`, for pendants of type `(0, 0)` is
`c₁ c₂ / (6 D)`, for pendants of types `(0, 1)` and `(1, 0)` is `(2 - c₁) c₂ / (6 D)`, and for
pendants of type `(1, 1)` is `(2 - c₁) (2 - c₂) / (6 D)`.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Theorem 2.6, p. 11, and the vector `v₁` in its proof, p. 12. -/
noncomputable def countLimit (q : Fin 2 → Sym2 (Fin 2) → ℝ) :
    EuclideanSpace ℝ ((Fin 2 × Sym2 (Fin 2)) ⊕ (Fin 2 × Fin 2)) :=
  let c₁ := 2 * q 0 s(0, 0) + q 0 s(0, 1)
  let c₂ := 2 * q 1 s(0, 0) + q 1 s(0, 1)
  WithLp.toLp 2 (Sum.elim
    (fun c => (if c.1 = 0 then q 0 c.2 * c₂ else q 1 c.2 * (2 - c₁)) / (3 * (2 - c₁ + c₂)))
    (fun p => (if p.1 = 0 then (if p.2 = 0 then c₁ * c₂ else (2 - c₁) * c₂)
      else (if p.2 = 0 then (2 - c₁) * c₂ else (2 - c₁) * (2 - c₂))) / (6 * (2 - c₁ + c₂))))

/-- **Condition (∗): every cherry type leads to every cherry type.** A cherry type is a pair
`(i, s)` of a branch-point type `i` and an unordered pair `s` of leaf types. A cherry of type
`(i, s)` leads in one step to a cherry of type `(j, t)` when `j` is one of the leaf types in `s`
and the propagation probability that a leaf of type `j` receives two new leaves whose types form
`t` is positive: branching at its leaf of type `j` can then attach a cherry of type `(j, t)`. The
condition holds when each of the six cherry types leads to each of them in finitely many steps.
The source's Remark 2.7 relaxes the condition to the cherry types that can appear; this condition
does not.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Theorem 2.6 and Remark 2.7, p. 11. -/
def CherriesCommunicate (q : Fin 2 → Sym2 (Fin 2) → ℝ) : Prop :=
  ∀ a b : Fin 2 × Sym2 (Fin 2),
    Relation.ReflTransGen (fun x y : Fin 2 × Sym2 (Fin 2) => y.1 ∈ x.2 ∧ 0 < q y.1 y.2) a b

/-- **Typed cherries in two-type ERM trees: mean, strong law, fluctuations and inference.** Let
`q i s ≥ 0` be propagation probabilities with `∑ s, q i s = 1` for each type `i`, with
`q 0 s(0, 0) ≠ 1` and `q 1 s(1, 1) ≠ 1`, and let `T n` be the two-type ERM tree with `n` leaves
grown from a leaf of type `i₀` with independent uniform noise. Put
`c₁ = 2 q 0 s(0, 0) + q 0 s(0, 1)`, `c₂ = 2 q 1 s(0, 0) + q 1 s(0, 1)` and `D = 2 - c₁ + c₂`.

1. (Mean.) If `c₁ - c₂ ∉ {2, -2}`, then for every `n ≥ 3` the mean number of leaves of type `0` is
   `c₂ n / D - (2 c₂ - D ν₁(2)) Γ(n - 1 + c₁ - c₂) / (D Γ(c₁ - c₂ + 1) Γ(n))`, where
   `ν₁(2) = c₁` if `i₀ = 0` and `ν₁(2) = c₂` if `i₀ = 1`.
2. (Strong law.) Under condition (∗) (`CherriesCommunicate q`), almost surely the vector of
   cherry and pendant counts divided by `n` converges to `countLimit q`; so cherries of type
   `(0, s)` have density `q 0 s c₂ / (3 D)`, cherries of type `(1, s)` density
   `q 1 s (2 - c₁) / (3 D)`, the four pendant types the densities in `countLimit`, and all
   cherries together density `1 / 3`.
3. (Fluctuations.) Under (∗) and `c₁ ≠ c₂`, if `c₁ - c₂ < 3 / 2`, then
   `(X(n) - n countLimit q) / √n` converges in distribution to a centred Gaussian law
   `N(0, Σ)` with some positive semidefinite `Σ`; if `c₁ - c₂ = 3 / 2`, the same holds with
   `√(n log n)` in place of `√n`.
4. (Inference.) Under (∗), almost surely, for each type `i` and pair `s`, the proportion of
   cherries of type `(i, s)` among the cherries with branch point of type `i` converges to
   `q i s`.

Clause 1 uses the denominator `Γ(c₁ - c₂ + 1)`; the source prints `Γ(c₁ - c₂ + 2)`, with which
the formula still satisfies the step of the recursion of its proof but does not give the
recursion's initial value `ν₁(2)` at `n = 2`. With the conventions `Γ(0) = 0` and `x / 0 = 0`,
the formula also covers `c₁ - c₂ = -1`. In clause 3 the source states the critical case with the
scale `n log n`, under which the centred counts tend to `0` by the strong law, and gives the
cherry block of the critical covariance in closed form, which is not restated here; its
statement of the fluctuations lists only `q 0 s(0, 0) ≠ 1`, `q 1 s(1, 1) ≠ 1` and `c₁ ≠ c₂`,
while its proof assumes the conditions of the strong law, as clause 3 does. The source states
clause 4 as an approximation for large trees.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Section 2: Lemma 2.1 (p. 5), Theorem 2.6 and Remark 2.7 (p. 11), Theorem 2.9 (p. 13) and
Corollary 2.11 (p. 15). -/
public theorem_wanted strong_law_typed_cherries {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → Ω → unitInterval × unitInterval)
    (hW : iIndepFun W P) (hunif : ∀ n, HasLaw (W n) volume P)
    (q : Fin 2 → Sym2 (Fin 2) → ℝ) (hq : ∀ i s, 0 ≤ q i s) (hsum : ∀ i, ∑ s, q i s = 1)
    (hq₀ : q 0 s(0, 0) ≠ 1) (hq₁ : q 1 s(1, 1) ≠ 1) (i₀ : Fin 2) :
    let T := typedERMTree q i₀ W
    let c₁ := 2 * q 0 s(0, 0) + q 0 s(0, 1)
    let c₂ := 2 * q 1 s(0, 0) + q 1 s(0, 1)
    (c₁ - c₂ ≠ 2 → c₁ - c₂ ≠ -2 → ∀ n : ℕ, 3 ≤ n →
      ∫ ω, ((leafTypes (T n ω)).count 0 : ℝ) ∂P =
        c₂ * n / (2 - c₁ + c₂) -
          (2 * c₂ - (2 - c₁ + c₂) * (if i₀ = 0 then c₁ else c₂)) *
              Real.Gamma (n - 1 + c₁ - c₂) /
            ((2 - c₁ + c₂) * Real.Gamma (c₁ - c₂ + 1) * Real.Gamma n)) ∧
    (CherriesCommunicate q → ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • countVector (T n ω)) atTop (𝓝 (countLimit q)) ∧
      Tendsto (fun n : ℕ => (∑ i, ∑ s, (cherryCount (T n ω) i s : ℝ)) / n) atTop
        (𝓝 (1 / 3))) ∧
    (CherriesCommunicate q → c₁ - c₂ ≠ 0 →
      (c₁ - c₂ < 3 / 2 → ∃ S, TendstoInDistribution
          (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • (countVector (T n ω) - (n : ℝ) • countLimit q))
          atTop id (fun _ => P) (multivariateGaussian 0 S) ∧ Matrix.PosSemidef S) ∧
      (c₁ - c₂ = 3 / 2 → ∃ S, TendstoInDistribution
          (fun (n : ℕ) ω => (Real.sqrt (n * Real.log n))⁻¹ •
            (countVector (T n ω) - (n : ℝ) • countLimit q))
          atTop id (fun _ => P) (multivariateGaussian 0 S) ∧ Matrix.PosSemidef S)) ∧
    (CherriesCommunicate q → ∀ᵐ ω ∂P, ∀ i s,
      Tendsto (fun n : ℕ => (cherryCount (T n ω) i s : ℝ) / ∑ t, (cherryCount (T n ω) i t : ℝ))
        atTop (𝓝 (q i s)))

/-! ### Examples -/

-- The tree of Figure 2 of the source: three leaves of type `0` and two of type `1`, one cherry
-- of type `(1, s(0, 0))`, one of type `(1, s(0, 1))` and one pendant of type `(1, 1)`.
example :
    let T : BinaryTree (Fin 2) :=
      .node 0 (.node 1 (.node 0 .nil .nil) (.node 0 .nil .nil))
        (.node 1 (.node 1 .nil .nil) (.node 1 (.node 0 .nil .nil) (.node 1 .nil .nil)))
    leafTypes T = [0, 0, 1, 0, 1] ∧ cherryCount T 1 s(0, 0) = 1 ∧ cherryCount T 1 s(0, 1) = 1 ∧
      cherryCount T 0 s(0, 0) = 0 ∧ pendantCount T 1 1 = 1 ∧ pendantCount T 0 1 = 0 ∧
      pendantCount T 1 0 = 0 := by
  decide

-- Branching at the second leaf of a cherry with children types `0, 1` attaches a cherry
-- below it and leaves a pendant of type `(1, 0)`.
example :
    branchAt (.node 1 (.node 0 .nil .nil) (.node 1 .nil .nil)) 1 0 0 =
      .node 1 (.node 0 .nil .nil) (.node 1 (.node 0 .nil .nil) (.node 0 .nil .nil)) ∧
    pendantCount
      (.node 1 (.node 0 .nil .nil) (.node 1 (.node 0 .nil .nil) (.node 0 .nil .nil))) 1 0 = 1 := by
  decide

-- Condition (∗) holds when every propagation probability is positive.
example : CherriesCommunicate (fun _ _ => (1 / 3 : ℝ)) := by
  rintro ⟨i, s⟩ ⟨j, t⟩
  induction s using Sym2.ind with
  | h x y =>
    refine Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (b := (x, s(0, 1))) ⟨Sym2.mem_mk_left x y, by norm_num⟩)
      ⟨?_, by norm_num⟩
    fin_cases j <;> simp

-- Condition (∗) fails when no leaf of type `0` ever receives children of types `0, 1`.
example (q : Fin 2 → Sym2 (Fin 2) → ℝ) (h : q 0 s(0, 1) = 0) : ¬ CherriesCommunicate q := by
  intro hq
  rcases (hq (0, s(0, 0)) (0, s(0, 1))).cases_tail with h' | ⟨c, -, -, hpos⟩
  · simp at h'
  · simp [h] at hpos

-- As stated on all six cherry types, condition (∗) holds exactly when all six propagation
-- probabilities are positive: the last step into a cherry type `(j, t)` needs `q j t > 0`.
example (q : Fin 2 → Sym2 (Fin 2) → ℝ) : CherriesCommunicate q ↔ ∀ i s, 0 < q i s := by
  classical
  refine ⟨fun hq i s => ?_, fun hq => ?_⟩
  · let a : Fin 2 × Sym2 (Fin 2) := if (i, s) = (0, s(0, 0)) then (1, s(0, 0)) else (0, s(0, 0))
    have ha : a ≠ (i, s) := by
      by_cases hb : (i, s) = (0, s(0, 0))
      · simp only [a, hb, ite_true]
        decide
      · simp only [a, hb, ite_false]
        exact fun e => hb e.symm
    rcases (hq a (i, s)).cases_tail with h' | ⟨c, -, -, hpos⟩
    · exact absurd h'.symm ha
    · exact hpos
  · rintro ⟨i, s⟩ ⟨j, t⟩
    induction s using Sym2.ind with
    | h x y =>
      refine Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (b := (x, s(0, 1))) ⟨Sym2.mem_mk_left x y, hq _ _⟩)
        ⟨?_, hq _ _⟩
      fin_cases j <;> simp

-- With all propagation probabilities `1 / 3`, so `c₁ = c₂ = 1`, the cherry density of each
-- cherry type is `1 / 18` and the density of pendants of type `(0, 0)` is `1 / 12`.
example :
    countLimit (fun _ _ => (1 / 3 : ℝ)) (Sum.inl (0, s(0, 0))) = 1 / 18 ∧
    countLimit (fun _ _ => (1 / 3 : ℝ)) (Sum.inr (0, 0)) = 1 / 12 := by
  norm_num [countLimit]

end WantedExt.Biology.TypedCherryStrongLawWanted
