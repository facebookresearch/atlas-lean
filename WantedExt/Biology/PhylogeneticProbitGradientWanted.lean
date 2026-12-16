/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.GaussianConditioning
public import Mathlib.Data.Tree.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # Conditional-precision gradients by two phylogenetic tree traversals -/

@[expose] public section

namespace WantedExt.Biology.PhylogeneticProbitGradientWanted

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators RealInnerProductSpace

/-- A tip label, or an internal node with the lengths to its left and right children.
Biological tips are nodes with two empty children. -/
abbrev NodeData (N : ℕ) := Option (Fin N) × (ℝ × ℝ)

def tipLabels {N : ℕ} : BinaryTree (NodeData N) → List (Fin N)
  | .nil => []
  | .node (some i, _) _ _ => [i]
  | .node (none, _) l r => tipLabels l ++ tipLabels r

def Admissible {N : ℕ} : BinaryTree (NodeData N) → Prop
  | .nil => False
  | .node (some _, _) l r => l = .nil ∧ r = .nil
  | .node (none, (t, s)) l r => Admissible l ∧ Admissible r ∧ 0 < t ∧ 0 < s

/-- Every taxon labels exactly one tip, and every branch has positive length. -/
def WellFormed {N : ℕ} (G : BinaryTree (NodeData N)) : Prop :=
  Admissible G ∧ (tipLabels G).Perm (List.finRange N)

/-- Shared root-to-tip path length; there is no branch above the root. -/
noncomputable def sharedPath {N : ℕ} : BinaryTree (NodeData N) → Fin N → Fin N → ℝ
  | .nil, _, _ => 0
  | .node (some _, _) _ _, _, _ => 0
  | .node (none, (t, s)) l r, i, j =>
      (if i ∈ tipLabels l ∧ j ∈ tipLabels l then t + sharedPath l i j else 0) +
        (if i ∈ tipLabels r ∧ j ∈ tipLabels r then s + sharedPath r i j else 0)

noncomputable def treeCovariance {N : ℕ} (G : BinaryTree (NodeData N)) (κ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ := fun i j => sharedPath G i j + κ⁻¹

/-- The mean and scalar variance multiplying the common trait covariance. -/
structure Message (P : ℕ) where
  variance : ℝ
  mean : Fin P → ℝ

/-- Real arithmetic operations and biological node visits, alongside the result.
Each scalar addition, subtraction, multiplication, division or reciprocal costs one.
Assignments, indexing and list bookkeeping are excluded from this arithmetic model. -/
structure Pass (α : Type*) where
  value : α
  operations : ℕ
  visits : ℕ

def rootMessage {N P : ℕ} : BinaryTree (NodeData N × Message P) → Message P
  | .nil => ⟨0, 0⟩
  | .node a _ _ => a.2

/-- The post-order combination of the messages `l`, `r` of two children on branches of lengths `t`,
`s`: variance v = ((l.variance + t)⁻¹ + (r.variance + s)⁻¹)⁻¹, mean v · ((l.variance + t)⁻¹ l.mean +
(r.variance + s)⁻¹ r.mean) (Zhang et al., eq. (3.18)). -/
noncomputable def combine {P : ℕ} (t s : ℝ) (l r : Message P) : Message P :=
  let a := (l.variance + t)⁻¹
  let b := (r.variance + s)⁻¹
  let v := (a + b)⁻¹
  ⟨v, fun j => v * (a * l.mean j + b * r.mean j)⟩

/-- Stores at tip i the message with variance 0 and mean X i, and at an unlabelled node with branch
lengths (t, s) the message `combine t s` of its children's messages; it counts 6 + 4P operations and
one visit per unlabelled node, and one visit per tip. -/
noncomputable def postorder {N P : ℕ} (X : Fin N → Fin P → ℝ) :
    BinaryTree (NodeData N) → Pass (BinaryTree (NodeData N × Message P))
  | .nil => ⟨.nil, 0, 0⟩
  | .node (some i, ts) _ _ =>
      ⟨.node ((some i, ts), ⟨0, X i⟩) .nil .nil, 0, 1⟩
  | .node (none, (t, s)) l r =>
      let L := postorder X l
      let R := postorder X r
      let m := combine t s (rootMessage L.value) (rootMessage R.value)
      ⟨.node ((none, (t, s)), m) L.value R.value,
        L.operations + R.operations + 6 + 4 * P, L.visits + R.visits + 1⟩

/-- Equation (3.20): combine the parent outside message with the sibling message,
then add the branch variance to the child. -/
noncomputable def descend {P : ℕ} (outside sibling : Message P) (s t : ℝ) : Message P :=
  let a := (sibling.variance + s)⁻¹
  let b := outside.variance⁻¹
  let v := (a + b)⁻¹
  ⟨v + t, fun j => v * (a * sibling.mean j + b * outside.mean j)⟩

/-- From the message `outside` at the root, an unlabelled node with branch lengths (t, s) passes
`descend outside m_r s t` to its left child and `descend outside m_l t s` to its right child (m_l,
m_r its children's post-order messages); it lists each tip with the message reaching it and counts
2(6 + 4P) operations and one visit per unlabelled node, one visit per tip. -/
noncomputable def preorder {N P : ℕ} : BinaryTree (NodeData N × Message P) →
    Message P → Pass (List (Fin N × Message P))
  | .nil, _ => ⟨[], 0, 0⟩
  | .node ((some i, _), _) _ _, outside => ⟨[(i, outside)], 0, 1⟩
  | .node ((none, (t, s)), _) l r, outside =>
      let L := preorder l (descend outside (rootMessage r) s t)
      let R := preorder r (descend outside (rootMessage l) t s)
      ⟨L.value ++ R.value, L.operations + R.operations + 2 * (6 + 4 * P),
        L.visits + R.visits + 1⟩

noncomputable def twoPass {N P : ℕ} (G : BinaryTree (NodeData N))
    (X : Fin N → Fin P → ℝ) (μ₀ : Fin P → ℝ) (κ : ℝ) :
    Pass (List (Fin N × Message P)) :=
  let B := postorder X G
  let A := preorder B.value ⟨κ⁻¹, μ₀⟩
  ⟨A.value, 1 + B.operations + A.operations, B.visits + A.visits⟩

structure TipResult (N P : ℕ) where
  tip : Fin N
  mean : Fin P → ℝ
  precision : Matrix (Fin P) (Fin P) ℝ
  action : Fin P → ℝ

/-- For each tip i of the two-pass list, returns its mean μ_i, Q_i = w_i⁻¹ • H and Q_i (X i − μ_i),
where (μ_i, w_i) is the message reaching i; adds 1 + P² + P + P(2P − 1) operations per tip; H is not
counted. -/
noncomputable def evaluate {N P : ℕ} (G : BinaryTree (NodeData N))
    (X : Fin N → Fin P → ℝ) (μ₀ : Fin P → ℝ) (κ : ℝ)
    (H : Matrix (Fin P) (Fin P) ℝ) : Pass (List (TipResult N P)) :=
  let A := twoPass G X μ₀ κ
  ⟨A.value.map (fun a =>
      let Pi := a.2.variance⁻¹ • H
      ⟨a.1, a.2.mean, Pi, Pi *ᵥ (X a.1 - a.2.mean)⟩),
    A.operations + A.value.length * (1 + P ^ 2 + P + P * (P + (P - 1))), A.visits⟩

abbrev Rest (N : ℕ) (i : Fin N) := {k : Fin N // k ≠ i}

def restData {N P : ℕ} (i : Fin N) (X : Fin N → Fin P → ℝ) :
    Rest N i × Fin P → ℝ := fun a => X a.1.val a.2

/-- The tip data on all of `Fin N` built from data `y` on the other tips, with tip `i` set to 0. -/
def fillRest {N P : ℕ} (i : Fin N) (y : Rest N i × Fin P → ℝ) :
    Fin N → Fin P → ℝ := fun k j => if h : k = i then 0 else y (⟨k, h⟩, j)

/-- The message reaching tip `i` in the two-pass list of `G`, `X`, `μ₀`, `κ` (its first entry for
`i`, ⟨0, 0⟩ if none); not counted. -/
noncomputable def messageAt {N P : ℕ} (G : BinaryTree (NodeData N))
    (X : Fin N → Fin P → ℝ) (μ₀ : Fin P → ℝ) (κ : ℝ) (i : Fin N) : Message P :=
  (((twoPass G X μ₀ κ).value.find? fun a => a.1 == i).map Prod.snd).getD ⟨0, 0⟩

noncomputable def conditionalMean {N P : ℕ} (G : BinaryTree (NodeData N))
    (μ₀ : Fin P → ℝ) (κ : ℝ) (i : Fin N) (y : Rest N i × Fin P → ℝ) : Fin P → ℝ :=
  (messageAt G (fillRest i y) μ₀ κ i).mean

noncomputable def conditionalPrecision {N P : ℕ} (G : BinaryTree (NodeData N))
    (κ : ℝ) (Sigma : Matrix (Fin P) (Fin P) ℝ) (i : Fin N) : Matrix (Fin P) (Fin P) ℝ :=
  (messageAt (P := P) G (fun _ _ => 0) (fun _ => 0) κ i).variance⁻¹ • Sigma⁻¹

/-- Log Gaussian density up to its additive normalizing constant, extended by zero
outside the binary orthant. Only its derivative inside that open orthant is asserted. -/
noncomputable def truncatedLogKernel {N P : ℕ} (Pb : ℕ) (Y : Fin N → Fin P → ℝ)
    (Ω : Matrix (Fin N × Fin P) (Fin N × Fin P) ℝ) (μ₀ : Fin P → ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin P)) : ℝ :=
  if ∀ i j, j.val < Pb → 0 < Y i j * z (i, j) then
    let d := z - toLp 2 (fun a => μ₀ a.2);
    -(1 / 2 : ℝ) * ⟪d, toEuclideanLin Ω⁻¹ d⟫
  else 0

/-- A classical Gauss–Jordan pivot on the augmented matrix `[A | I]`.
The normalized pivot row is cached before updating the other rows. -/
noncomputable def densePivot {N : ℕ}
    (A : Matrix (Fin N) (Fin N ⊕ Fin N) ℝ) (k : Fin N) :
    Matrix (Fin N) (Fin N ⊕ Fin N) ℝ :=
  let row := fun j => A k j / A k (.inl k)
  fun i j => if i = k then row j else A i j - A i (.inl k) * row j

/-- Gauss–Jordan elimination without row exchanges on [A | I], pivoting at k = 0, …, N − 1,
returning the right block (A⁻¹ when every pivot met is nonzero; not proved here). Each pivot divides
2N entries and does one multiplication and one subtraction at every entry of the other N − 1 rows.
-/
noncomputable def denseInverse {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Pass (Matrix (Fin N) (Fin N) ℝ) :=
  let B := (List.finRange N).foldl (fun S k =>
      ⟨densePivot S.value k, S.operations + 2 * N + 4 * N * (N - 1), S.visits + 1⟩)
    (⟨MetaMathlibExt.blockRow A 1, 0, 0⟩ :
      Pass (Matrix (Fin N) (Fin N ⊕ Fin N) ℝ))
  ⟨B.value.submatrix id Sum.inr, B.operations, B.visits⟩

/-- **Conditional-precision gradient for the phylogenetic multivariate probit model.**
Let `G` be a well-formed tree on `N ≥ 1` taxa (each taxon labels exactly one tip, every branch has
positive length), `P ≥ 1`, `κ > 0`, `Σ` positive definite, `H = Σ⁻¹`, `Ψ = V_G + κ⁻¹ 1 1ᵀ`,
`Ω = Ψ ⊗ Σ` in taxon-major order `vec(Xᵀ)`.

The cached post-order and pre-order recurrences (3.18) and (3.20) give the means
and precisions of each tip conditional on the others, and their residual products
are exactly the blocks of `Ω⁻¹ (vec(Xᵀ) - vec(Mᵀ))`. Conditional laws use
`MetaMathlibExt.condDistrib_multivariateGaussian`; measurability and a probability
measure are explicit. Inside the binary orthant the log-density gradient is the
negative of this product.

Each pass visits every biological node once. In the unit-cost real arithmetic model
of `Pass`, all messages cost at most `31 N P` operations and forming all precisions
and gradient blocks costs at most `40 N P²`. These bounds are uniform in the tree,
so they apply after a tree change. Trait precision is supplied: its separate
`O(P³)` preprocessing is excluded, as in the source's comparison. Classical dense
Gauss–Jordan inversion of `Ψ` instead costs between `2 N³` and `4 N³` operations.
Finite nonempty taxa and traits, positive branches and nonsingular covariance
make the ordinary Gaussian conditional laws proper.

Source: Z. Zhang, A. Nishimura, P. Bastide, X. Ji, R. P. Payne, P. Goulder,
P. Lemey and M. A. Suchard, "Large-scale inference of correlation among mixed-type
biological traits with phylogenetic multivariate probit models", Sections 2 and
3.1.3, Proposition 1 and Equations (3.18)–(3.20),
https://doi.org/10.48550/arXiv.1912.09185. The source does not prove the explicit operation bounds,
the visit counts or the Gauss–Jordan bounds; it states the costs as O(NP), O(NP²) and O(N³). -/
theorem_wanted phylogeneticProbit_conditionalPrecision_gradient (N P : ℕ)
    (hN : 0 < N) (hP : 0 < P) (G : BinaryTree (NodeData N)) (hG : WellFormed G)
    (μ₀ : Fin P → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (Sigma H : Matrix (Fin P) (Fin P) ℝ) (hSigma : Sigma.PosDef) (hH : H = Sigma⁻¹)
    (X : Fin N → Fin P → ℝ) :
    let Ψ := treeCovariance G κ
    let Ω := Matrix.kronecker Ψ Sigma
    let R := evaluate G X μ₀ κ H
    Ω.PosDef ∧
    (∀ i, ∃ r ∈ R.value, r.tip = i ∧
      r.mean = conditionalMean G μ₀ κ i (restData i X) ∧
      r.precision = conditionalPrecision G κ Sigma i ∧
      ∀ j, r.action j =
        (Ω⁻¹ *ᵥ (fun a => X a.1 a.2 - μ₀ a.2)) (i, j)) ∧
    (∀ i, (conditionalPrecision G κ Sigma i).PosDef) ∧
    (∀ (S : Type*) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
      (V : S → EuclideanSpace ℝ (Fin N × Fin P)), Measurable V →
      Q.map V = multivariateGaussian (toLp 2 (fun a => μ₀ a.2)) Ω →
      ∀ i, ∀ᵐ y ∂Q.map (fun ω => toLp 2 (fun a : Rest N i × Fin P => V ω (a.1.val, a.2))),
        condDistrib (fun ω => toLp 2 (fun j : Fin P => V ω (i, j)))
          (fun ω => toLp 2 (fun a : Rest N i × Fin P => V ω (a.1.val, a.2))) Q y =
          multivariateGaussian (toLp 2 (conditionalMean G μ₀ κ i (ofLp y)))
            (conditionalPrecision G κ Sigma i)⁻¹) ∧
    (∀ (Pb : ℕ) (Y : Fin N → Fin P → ℝ), Pb ≤ P →
      (∀ i j, j.val < Pb → 0 < Y i j * X i j) →
      HasGradientAt (truncatedLogKernel Pb Y Ω μ₀)
        (-toLp 2 (Ω⁻¹ *ᵥ (fun a => X a.1 a.2 - μ₀ a.2)))
        (toLp 2 (fun a => X a.1 a.2))) ∧
    (postorder X G).visits = 2 * N - 1 ∧
    (preorder (postorder X G).value ⟨κ⁻¹, μ₀⟩).visits = 2 * N - 1 ∧
    (twoPass G X μ₀ κ).operations ≤ 31 * N * P ∧
    R.operations ≤ 40 * N * P ^ 2 ∧
    (denseInverse Ψ).value = Ψ⁻¹ ∧
    2 * N ^ 3 ≤ (denseInverse Ψ).operations ∧
    (denseInverse Ψ).operations ≤ 4 * N ^ 3

end WantedExt.Biology.PhylogeneticProbitGradientWanted
