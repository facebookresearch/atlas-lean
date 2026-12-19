/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Tree.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # Soules matrices on a binary tree

Each fork separates its child leaf sets by a normalized contrast. Mixing the two child
principal columns gives the new principal column and that contrast, leaving all other
columns unchanged on their supports.
-/

public noncomputable section
namespace Matrix.Soules
open Matrix Finset
open scoped BigOperators Matrix

/-- **Leaf coordinates of a full binary tree.** A terminal node has one coordinate; at a
fork the coordinates of the two children are disjoint. Internal labels are eigenvalues.

Source: K. Devriendt, R. Lambiotte and P. Van Mieghem, *Constructing Laplacian matrices with
Soules vectors: inverse eigenvalue problem and applications*,
[arXiv:1909.11282v1](https://arxiv.org/pdf/1909.11282v1), Definition 2.2,
p. 3 and §3, (3.1), p. 5. -/
abbrev Leaf : BinaryTree ℝ → Type
  | .nil => Unit
  | .node _ l r => Leaf l ⊕ Leaf r

/-- **Branch coordinates of a full binary tree.** Every internal node supplies one contrast:
at a fork there is the fork itself and there are the internal nodes of its two children.

Source: K. Devriendt, R. Lambiotte and P. Van Mieghem, *Constructing Laplacian matrices with
Soules vectors: inverse eigenvalue problem and applications*,
[arXiv:1909.11282v1](https://arxiv.org/pdf/1909.11282v1), §3, (3.1), p. 5. -/
abbrev Fork : BinaryTree ℝ → Type
  | .nil => Empty
  | .node _ l r => Option (Fork l ⊕ Fork r)

instance leafFintype : (T : BinaryTree ℝ) → Fintype (Leaf T)
  | .nil => inferInstanceAs (Fintype Unit)
  | .node _ l r =>
    letI := leafFintype l
    letI := leafFintype r
    inferInstanceAs (Fintype (Leaf l ⊕ Leaf r))

instance forkFintype : (T : BinaryTree ℝ) → Fintype (Fork T)
  | .nil => inferInstanceAs (Fintype Empty)
  | .node _ l r =>
    letI := forkFintype l
    letI := forkFintype r
    inferInstanceAs (Fintype (Option (Fork l ⊕ Fork r)))

instance leafDecEq : (T : BinaryTree ℝ) → DecidableEq (Leaf T)
  | .nil => inferInstanceAs (DecidableEq Unit)
  | .node _ l r =>
    letI := leafDecEq l
    letI := leafDecEq r
    inferInstanceAs (DecidableEq (Leaf l ⊕ Leaf r))

instance forkDecEq : (T : BinaryTree ℝ) → DecidableEq (Fork T)
  | .nil => inferInstanceAs (DecidableEq Empty)
  | .node _ l r =>
    letI := forkDecEq l
    letI := forkDecEq r
    inferInstanceAs (DecidableEq (Option (Fork l ⊕ Fork r)))

/-- **Leaf-weight norm.** The norm on a subtree is the square root of the sum of the
squares of the weights of all its leaves.

Source: K. Devriendt, R. Lambiotte and P. Van Mieghem, *Constructing Laplacian matrices with
Soules vectors: inverse eigenvalue problem and applications*,
[arXiv:1909.11282v1](https://arxiv.org/pdf/1909.11282v1), (3.1), p. 5. -/
@[expose] def weightNorm {T : BinaryTree ℝ} (x : Leaf T → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- **Soules matrix from a weighted binary tree.** For positive leaf weights the principal
column is the normalized weight vector. A fork with child weight norms $a,b$ and total
norm $c$ has contrast equal to $b/c$ times the normalized left weight vector and $-a/c$
times the normalized right weight vector, and zero outside the fork.

Source: K. Devriendt, R. Lambiotte and P. Van Mieghem, *Constructing Laplacian matrices with
Soules vectors: inverse eigenvalue problem and applications*,
[arXiv:1909.11282v1](https://arxiv.org/pdf/1909.11282v1), §3, (3.1), p. 5.
They attribute the tree construction to Elsner, Nabben and Neumann [19] and the earlier
ordered basis to Soules [45] (as attributed, not read separately). -/
@[expose] def basisMatrix : (T : BinaryTree ℝ) → (Leaf T → ℝ) → Matrix (Leaf T) (Option (Fork T)) ℝ
  | .nil, _ => of fun _ _ ↦ 1
  | .node _ l r, x =>
    let y := x ∘ Sum.inl; let z := x ∘ Sum.inr
    let a := weightNorm (T := l) y / weightNorm x
    let b := weightNorm (T := r) z / weightNorm x
    let L := (basisMatrix l y)ᵀ; let R := (basisMatrix r z)ᵀ
    (of fun k ↦ match k with
      | none => Sum.elim (a • L none) (b • R none)
      | some none => Sum.elim (b • L none) ((-a) • R none)
      | some (some (.inl i)) => Sum.elim (L (some i)) 0
      | some (some (.inr j)) => Sum.elim 0 (R (some j)))ᵀ

private abbrev col {T} (x : Leaf T → ℝ) (j : Option (Fork T)) : Leaf T → ℝ :=
  fun i ↦ basisMatrix T x i j

private abbrev left {v l r} (x : Leaf (.node v l r) → ℝ) : Leaf l → ℝ := x ∘ Sum.inl

private abbrev right {v l r} (x : Leaf (.node v l r) → ℝ) : Leaf r → ℝ := x ∘ Sum.inr

private abbrev ca {v l r} (x : Leaf (.node v l r) → ℝ) := weightNorm (left x) / weightNorm x

private abbrev cb {v l r} (x : Leaf (.node v l r) → ℝ) := weightNorm (right x) / weightNorm x

private lemma cn {v l r} (x : Leaf (.node v l r) → ℝ) : col x none =
    Sum.elim (ca x • col (left x) none) (cb x • col (right x) none) := rfl

private lemma norm_sq {T} (x : Leaf T → ℝ) : weightNorm x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma norm_split {v l r} (x : Leaf (.node v l r) → ℝ) :
    weightNorm x ^ 2 = weightNorm (left x) ^ 2 + weightNorm (right x) ^ 2 := by
  simp only [norm_sq]; exact Fintype.sum_sum_type _

private lemma norm_pos {T} (x : Leaf T → ℝ) (pos : ∀ i, 0 < x i) : 0 < weightNorm x := by
  have hT : Nonempty (Leaf T) := by
    clear pos x
    induction T with
    | nil => exact ⟨()⟩
    | node _ _ _ a _ => exact a.map Sum.inl
  exact Real.sqrt_pos.mpr (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (pos i)) univ_nonempty)

private lemma circle {v l r} (x : Leaf (.node v l r) → ℝ) (pos : ∀ i, 0 < x i) :
    ca x ^ 2 + cb x ^ 2 = 1 := by
  have h := (norm_pos x pos).ne'; dsimp [ca, cb]; field_simp; linarith only [norm_split x]

private lemma main_col (T : BinaryTree ℝ) (x : Leaf T → ℝ) (pos : ∀ i, 0 < x i) (i : Leaf T) :
    col x none i = x i / weightNorm x := by
  induction T with
  | nil =>
    change 1 = x i / Real.sqrt (∑ j : Unit, x j ^ 2)
    cases i; simp [Real.sqrt_sq (pos ()).le, (pos ()).ne']
  | node v l r ihl ihr =>
    rw [cn]; cases i with
    | inl i =>
      change ca x * col (left x) none i = _; rw [ihl (left x) (fun k ↦ pos (.inl k)) i]
      dsimp only [ca]; field_simp [(norm_pos (left x) (fun k ↦ pos (.inl k))).ne']; rfl
    | inr i =>
      change cb x * col (right x) none i = _; rw [ihr (right x) (fun k ↦ pos (.inr k)) i]
      dsimp only [cb]; field_simp [(norm_pos (right x) (fun k ↦ pos (.inr k))).ne']; rfl

-- Mix the two principal columns by an orthogonal two-dimensional change of basis.
-- Extend every other child column by zero on the opposite side.
private def mix {A B C D : Type} (L : Option C → A → ℝ) (R : Option D → B → ℝ)
    (a b : ℝ) : Option (Option (C ⊕ D)) → A ⊕ B → ℝ
  | none => Sum.elim (a • L none) (b • R none)
  | some none => Sum.elim (b • L none) ((-a) • R none)
  | some (some (.inl i)) => Sum.elim (L (some i)) 0
  | some (some (.inr j)) => Sum.elim 0 (R (some j))

private lemma mix_gram {A B C D : Type} [Fintype A] [Fintype B] [DecidableEq C] [DecidableEq D]
    (L : Option C → A → ℝ) (R : Option D → B → ℝ) (a b : ℝ) (norm : a ^ 2 + b ^ 2 = 1)
    (hl : ∀ i j, L i ⬝ᵥ L j = if i = j then 1 else 0)
    (hr : ∀ i j, R i ⬝ᵥ R j = if i = j then 1 else 0) (i j : Option (Option (C ⊕ D))) :
    mix L R a b i ⬝ᵥ mix L R a b j = if i = j then 1 else 0 := by
  rcases i with _ | (_ | (i | i)) <;> rcases j with _ | (_ | (j | j)) <;>
    simp [mix, smul_dotProduct, dotProduct_smul, hl, hr, smul_eq_mul] <;> nlinarith only [norm]

private lemma gram (T : BinaryTree ℝ) (x : Leaf T → ℝ) (pos : ∀ i, 0 < x i)
    (k j : Option (Fork T)) : col x k ⬝ᵥ col x j = if k=j then 1 else 0 := by
  induction T with
  | nil =>
    cases k with
    | none =>
      cases j with
      | none => change (∑ _ : Unit, (1 : ℝ) * 1) = _; simp
      | some b => exact b.elim
    | some b => exact b.elim
  | node v l r ihl ihr =>
    have glue (b : Option (Fork (.node v l r))) :
        col x b = mix (col (left x)) (col (right x)) (ca x) (cb x) b := by
      rcases b with _ | (_ | (i | i)) <;> rfl
    rw [glue k, glue j]
    exact mix_gram (col (left x)) (col (right x)) (ca x) (cb x) (circle x pos)
      (ihl (left x) (fun i ↦ pos (.inl i))) (ihr (right x) (fun i ↦ pos (.inr i))) k j

private lemma card_eq (T : BinaryTree ℝ) : Fintype.card (Leaf T) = Fintype.card (Fork T) + 1 := by
  induction T with
  | nil => rfl
  | node _ l r hl hr =>
    change Fintype.card (Leaf l ⊕ Leaf r) = Fintype.card (Option (Fork l ⊕ Fork r)) + 1
    simp only [Fintype.card_sum, Fintype.card_option, hl, hr]; omega

/-- **Orthogonality of the binary-tree Soules basis.** For positive leaf weights the matrix
of the principal vector and the subtree contrasts has orthonormal columns and rows.

Source: K. Devriendt, R. Lambiotte and P. Van Mieghem, *Constructing Laplacian matrices with
Soules vectors: inverse eigenvalue problem and applications*,
[arXiv:1909.11282v1](https://arxiv.org/pdf/1909.11282v1), (3.1) and the
construction direction of Theorem 3.2, p. 5, attributed to Elsner, Nabben and Neumann [19]
(not read separately). The single-leaf case is proved here with the one-by-one identity. -/
theorem orthogonal (T : BinaryTree ℝ) (x : Leaf T → ℝ) (pos : ∀ i, 0 < x i) :
    let R := basisMatrix T x
    Rᵀ * R = 1 ∧ R * Rᵀ = 1 := by
  let R := basisMatrix T x
  have h : Rᵀ * R = 1 := by
    ext i j; exact (gram T x pos i j).trans Matrix.one_apply.symm
  have e : Option (Fork T) ≃ Leaf T := Fintype.equivOfCardEq (by rw [Fintype.card_option, card_eq])
  exact ⟨h, (Matrix.mul_eq_one_comm_of_equiv e).mp h⟩

/-- **Principal Soules column.** For positive leaf weights the principal column has entries
$x_i/\|x\|_2$, including on a tree with a single leaf.

Source: K. Devriendt, R. Lambiotte and P. Van Mieghem, *Constructing Laplacian matrices with
Soules vectors: inverse eigenvalue problem and applications*,
[arXiv:1909.11282v1](https://arxiv.org/pdf/1909.11282v1), (3.1), p. 5.
The terminal-root case is proved here. -/
theorem principal_column (T : BinaryTree ℝ) (x : Leaf T → ℝ) (pos : ∀ i, 0 < x i) (i : Leaf T) :
    basisMatrix T x i none = x i / weightNorm x := main_col T x pos i

/-- **Eigenvalue labels of the Soules columns.** The principal vector has the specified
principal eigenvalue. Each contrast has the label of its own internal tree node.

Source: K. Devriendt, R. Lambiotte and P. Van Mieghem, *Constructing Laplacian matrices with
Soules vectors: inverse eigenvalue problem and applications*,
[arXiv:1909.11282v1](https://arxiv.org/pdf/1909.11282v1), §3.1, pp. 7–8. -/
@[expose] def eigenvalues : (T : BinaryTree ℝ) → ℝ → Option (Fork T) → ℝ
  | .nil, p, none => p
  | .nil, _, some k => k.elim
  | .node _ _ _, p, none => p
  | .node v _ _, _, some none => v
  | .node v l _, _, some (some (.inl k)) => eigenvalues l v (some k)
  | .node v _ r, _, some (some (.inr k)) => eigenvalues r v (some k)

/-- **Lowest common ancestor of two leaves.** Two leaves in different child subtrees meet
at the current fork; leaves in the same subtree meet at their lowest common ancestor there.
The lowest common ancestor of a leaf with itself is that leaf.

Source: K. Devriendt, R. Lambiotte and P. Van Mieghem, *Constructing Laplacian matrices with
Soules vectors: inverse eigenvalue problem and applications*,
[arXiv:1909.11282v1](https://arxiv.org/pdf/1909.11282v1), §2, p. 4, for the first common
ancestor, including $\alpha_{ii}=i$. Equation (3.4), p. 8, uses this ancestor. -/
@[expose] def ancestor : (T : BinaryTree ℝ) → Leaf T → Leaf T → Leaf T ⊕ Fork T
  | .nil, _, _ => .inl ()
  | .node _ l _, .inl i, .inl j => Sum.map Sum.inl (fun k ↦ some (.inl k)) (ancestor l i j)
  | .node _ _ r, .inr i, .inr j => Sum.map Sum.inr (fun k ↦ some (.inr k)) (ancestor r i j)
  | .node _ _ _, .inl _, .inr _ => .inr none
  | .node _ _ _, .inr _, .inl _ => .inr none

/-- **Soules node function.** For strictly positive leaf weights, start with the principal-column
label as the parent label.
At each internal node add the parent label minus the node label, divided by the squared
weight norm on that subtree. At a leaf add the parent label divided by the squared leaf
weight. The node value is the sum of these increments along the path from the root.

Source: K. Devriendt, R. Lambiotte and P. Van Mieghem, *Constructing Laplacian matrices with
Soules vectors: inverse eigenvalue problem and applications*,
[arXiv:1909.11282v1](https://arxiv.org/pdf/1909.11282v1), §3.1, (3.2), p. 7.
For a tree consisting of a single leaf, the value is defined here as the principal label
divided by its squared weight. -/
@[expose] def nodeValue : (T : BinaryTree ℝ) → (Leaf T → ℝ) → ℝ → Leaf T ⊕ Fork T → ℝ
  | .nil, x, p, _ => p / weightNorm x ^ 2
  | .node v l r, x, p, a => (p - v) / weightNorm x ^ 2 + match a with
    | .inl (.inl i) => nodeValue l (x ∘ Sum.inl) v (.inl i)
    | .inl (.inr j) => nodeValue r (x ∘ Sum.inr) v (.inl j)
    | .inr none => 0
    | .inr (some (.inl k)) => nodeValue l (x ∘ Sum.inl) v (.inr k)
    | .inr (some (.inr k)) => nodeValue r (x ∘ Sum.inr) v (.inr k)

private abbrev delta {v l r} (x : Leaf (.node v l r) → ℝ) (p : ℝ) := (p - v) / weightNorm x ^ 2

private lemma downL {v l r} (x : Leaf (.node v l r) → ℝ) (p : ℝ) (a : Leaf l ⊕ Fork l) :
    nodeValue (.node v l r) x p (Sum.map Sum.inl (fun k ↦ some (.inl k)) a) =
      delta x p + nodeValue l (left x) v a := by rcases a with i | k <;> rfl

private lemma downR {v l r} (x : Leaf (.node v l r) → ℝ) (p : ℝ) (a : Leaf r ⊕ Fork r) :
    nodeValue (.node v l r) x p (Sum.map Sum.inr (fun k ↦ some (.inr k)) a) =
      delta x p + nodeValue r (right x) v a := by rcases a with i | k <;> rfl

private lemma lambda_none (T : BinaryTree ℝ) (p) : eigenvalues T p none = p := by cases T <;> rfl

private lemma lambda_some (T : BinaryTree ℝ) (p q) (k : Fork T) :
    eigenvalues T p (some k) = eigenvalues T q (some k) := by
  cases T with
  | nil => exact k.elim
  | node _ l r => rcases k with _ | (k | k) <;> rfl

private def remainder {T} (x : Leaf T → ℝ) (i j : Leaf T) :=
  ∑ k : Fork T, col x (some k) i * eigenvalues T 0 (some k) * col x (some k) j

private def kernel {T} (x : Leaf T → ℝ) (p : ℝ) (i j : Leaf T) :=
  col x none i * p * col x none j + remainder x i j

private lemma mat_apply (T : BinaryTree ℝ) (x : Leaf T → ℝ) (p : ℝ) (i j : Leaf T) :
    (basisMatrix T x * diagonal (eigenvalues T p) * (basisMatrix T x)ᵀ) i j = kernel x p i j := by
  rw [Matrix.mul_apply, Fintype.sum_option]; simp only [mul_diagonal, transpose_apply, lambda_none]
  change _ = _ + ∑ k : Fork T, _
  simp_rw [lambda_some T p 0]

-- After removing the common principal projector, the two child kernels decouple.
-- The two mixing coefficients satisfy a² + b² = 1, cancelling the mixed terms.
private lemma split_kernel {v l r} (x : Leaf (.node v l r) → ℝ) (pos : ∀ i, 0 < x i) (p : ℝ)
    (i j : Leaf (.node v l r)) :
    kernel x p i j = (p - v) * col x none i * col x none j +
      (match i, j with
       | .inl a, .inl b => kernel (left x) v a b
       | .inr a, .inr b => kernel (right x) v a b
       | _, _ => 0) := by
  have expand : remainder x i j = col x (some none) i * v * col x (some none) j +
      (∑ k : Fork l, col x (some (some (.inl k))) i * eigenvalues l 0 (some k) *
        col x (some (some (.inl k))) j) +
      (∑ k : Fork r, col x (some (some (.inr k))) i * eigenvalues r 0 (some k) *
        col x (some (some (.inr k))) j) := by
    unfold remainder
    change (∑ k : Option (Fork l ⊕ Fork r), _) = _
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    have el (k : Fork l) : eigenvalues (.node v l r) 0 (some (some (.inl k))) =
        eigenvalues l 0 (some k) := lambda_some l v 0 k
    have er (k : Fork r) : eigenvalues (.node v l r) 0 (some (some (.inr k))) =
        eigenvalues r 0 (some k) := lambda_some r v 0 k
    simp only [el, er, show eigenvalues (.node v l r) 0 (some none) = v from rfl]; ring
  have nL (i : Leaf l) : col x none (.inl i) = ca x * col (left x) none i := rfl
  have nR (i : Leaf r) : col x none (.inr i) = cb x * col (right x) none i := rfl
  have fL (i : Leaf l) : col x (some none) (.inl i) = cb x * col (left x) none i := rfl
  have fR (i : Leaf r) : col x (some none) (.inr i) = -ca x * col (right x) none i := rfl
  have ll (k : Fork l) (i : Leaf l) : col x (some (some (.inl k))) (.inl i) =
      col (left x) (some k) i := rfl
  have rr (k : Fork r) (i : Leaf r) : col x (some (some (.inr k))) (.inr i) =
      col (right x) (some k) i := rfl
  have lr (k : Fork l) (i : Leaf r) : col x (some (some (.inl k))) (.inr i) = 0 := rfl
  have rl (k : Fork r) (i : Leaf l) : col x (some (some (.inr k))) (.inl i) = 0 := rfl
  rw [kernel, expand]
  cases i with
  | inl i => cases j with
    | inl j =>
      simp only [nL, fL, ll, rl, zero_mul, sum_const_zero, add_zero, kernel, remainder]
      linear_combination (v * col (left x) none i * col (left x) none j) * circle x pos
    | inr j =>
      simp only [nL, nR, fL, fR, lr, rl, zero_mul, mul_zero, sum_const_zero, add_zero]; ring
  | inr i => cases j with
    | inl j =>
      simp only [nL, nR, fL, fR, lr, rl, zero_mul, mul_zero, sum_const_zero, add_zero]; ring
    | inr j =>
      simp only [nR, fR, rr, lr, zero_mul, sum_const_zero, add_zero, kernel, remainder]
      linear_combination (v * col (right x) none i * col (right x) none j) * circle x pos

private lemma kernel_ancestor (T : BinaryTree ℝ) (x : Leaf T → ℝ) (pos : ∀ i, 0 < x i) (p : ℝ)
    (i j : Leaf T) : kernel x p i j = x i * x j * nodeValue T x p (ancestor T i j) := by
  induction T generalizing p with
  | nil =>
    change (1 : ℝ) * p * 1 + (∑ k : Empty, _) = _
    cases i; cases j; simp [nodeValue, weightNorm, Real.sqrt_sq (pos ()).le]
    field_simp [(pos ()).ne']
  | node v l r ihl ihr =>
    rw [split_kernel x pos p, main_col _ x pos, main_col _ x pos]
    cases i with
    | inl i => cases j with
      | inl j =>
        dsimp only
        rw [ancestor, downL, ihl (left x) (fun a ↦ pos (.inl a)) v i j]
        dsimp only [left, Function.comp_apply, delta]
        ring
      | inr j => rw [ancestor]; change _ = _ * (_ + 0); dsimp only [delta]; ring
    | inr i => cases j with
      | inl j => rw [ancestor]; change _ = _ * (_ + 0); dsimp only [delta]; ring
      | inr j =>
        dsimp only
        rw [ancestor, downR, ihr (right x) (fun a ↦ pos (.inr a)) v i j]
        dsimp only [right, Function.comp_apply, delta]
        ring

/-- **Entries of a matrix with Soules eigenvectors.** For positive leaf weights and arbitrary
real spectral labels, the entry in leaf row $i$ and leaf column $j$ of $R\Lambda R^T$ is
$x_i x_j$ times the node function at their lowest common ancestor. This includes the diagonal,
where the common ancestor is the leaf itself.

Source: K. Devriendt, R. Lambiotte and P. Van Mieghem, *Constructing Laplacian matrices with
Soules vectors: inverse eigenvalue problem and applications*,
[arXiv:1909.11282v1](https://arxiv.org/pdf/1909.11282v1), (3.2), p. 7,
Theorem 3.5, (3.4), p. 8, and Appendix B, pp. 21–22. The single-leaf case is proved here. -/
theorem entry_eq (T : BinaryTree ℝ) (x : Leaf T → ℝ) (pos : ∀ i, 0 < x i) (p : ℝ)
    (i j : Leaf T) :
    (basisMatrix T x * diagonal (eigenvalues T p) * (basisMatrix T x)ᵀ) i j =
      x i * x j * nodeValue T x p (ancestor T i j) :=
  (mat_apply ..).trans (kernel_ancestor T x pos p i j)

/-- **Ancestor order for the internal eigenvalues.** Each internal label is at most the
label passed down by its parent. The two child subtrees are compared with the current fork,
not with each other. Leaves carry no eigenvalue constraint.

Source: K. Devriendt, R. Lambiotte and P. Van Mieghem, *Constructing Laplacian matrices with
Soules vectors: inverse eigenvalue problem and applications*,
[arXiv:1909.11282v1](https://arxiv.org/pdf/1909.11282v1), Definition 3.3,
p. 6, and (3.3), p. 8. -/
@[expose] def OrderedBelow : BinaryTree ℝ → ℝ → Prop
  | .nil, _ => True
  | .node v l r, p => v ≤ p ∧ OrderedBelow l v ∧ OrderedBelow r v

private lemma different (T : BinaryTree ℝ) (i j : Leaf T) (ne : i ≠ j) :
    ∃ k : Fork T, ancestor T i j = Sum.inr k := by
  induction T with
  | nil => exact (ne (Subsingleton.elim _ _)).elim
  | node v l r hl hr =>
    cases i with
    | inl i => cases j with
      | inl j =>
        obtain ⟨k, h⟩ := hl i j (fun eq ↦ ne (congrArg Sum.inl eq))
        exact ⟨some (.inl k), by rw [ancestor, h]; rfl⟩
      | inr j => exact ⟨none, rfl⟩
    | inr i => cases j with
      | inl j => exact ⟨none, rfl⟩
      | inr j =>
        obtain ⟨k, h⟩ := hr i j (fun eq ↦ ne (congrArg Sum.inr eq))
        exact ⟨some (.inr k), by rw [ancestor, h]; rfl⟩

private lemma internal_nonneg (T : BinaryTree ℝ) (x : Leaf T → ℝ) (p : ℝ)
    (ord : OrderedBelow T p) (k : Fork T) : 0 ≤ nodeValue T x p (.inr k) := by
  induction T generalizing p with
  | nil => exact k.elim
  | node v l r hl hr =>
    have inc : 0 ≤ delta x p := div_nonneg (sub_nonneg.mpr ord.1) (sq_nonneg _)
    rcases k with _ | (b | b)
    · exact add_nonneg inc le_rfl
    · exact add_nonneg inc (hl (left x) v ord.2.1 b)
    · exact add_nonneg inc (hr (right x) v ord.2.2 b)

/-- **Strictly positive off-diagonal entries for ordered Soules eigenvalues.** Suppose the
leaf weights are positive, the principal eigenvalue strictly exceeds the root label, and
internal labels weakly decrease along the branches. Then every off-diagonal entry of the
matrix reconstructed from these eigenvalues and the Soules basis is strictly positive.
No ordering between incomparable nodes and no diagonal positivity are required.

Source: K. Devriendt, R. Lambiotte and P. Van Mieghem, *Constructing Laplacian matrices with
Soules vectors: inverse eigenvalue problem and applications*,
[arXiv:1909.11282v1](https://arxiv.org/pdf/1909.11282v1), Proposition 3.6,
p. 8. Under the ancestor order, strict domination of the root is equivalent to strict
principal domination of all internal labels. -/
theorem offDiagonal_pos {v : ℝ} {l r : BinaryTree ℝ} (x : Leaf (.node v l r) → ℝ)
    (pos : ∀ i, 0 < x i) {p : ℝ} (strict : v < p) (hl : OrderedBelow l v)
    (hr : OrderedBelow r v) (i j : Leaf (.node v l r)) (ne : i ≠ j) :
    let T := BinaryTree.node v l r
    0 < (basisMatrix T x * diagonal (eigenvalues T p) * (basisMatrix T x)ᵀ) i j := by
  obtain ⟨k, h⟩ := different _ i j ne
  dsimp only
  rw [entry_eq _ x pos p i j, h]
  apply mul_pos (mul_pos (pos i) (pos j))
  have inc : 0 < delta x p := div_pos (sub_pos.mpr strict) (sq_pos_of_pos (norm_pos x pos))
  rcases k with _ | (b | b)
  · exact add_pos_of_pos_of_nonneg inc le_rfl
  · exact add_pos_of_pos_of_nonneg inc (internal_nonneg l (left x) v hl b)
  · exact add_pos_of_pos_of_nonneg inc (internal_nonneg r (right x) v hr b)

end Matrix.Soules
