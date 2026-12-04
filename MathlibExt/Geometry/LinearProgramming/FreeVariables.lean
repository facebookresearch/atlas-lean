/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.LinearProgramming
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Nonnegative and free variables in linear programs

`LinearProgram.feasible` is the polyhedron `{x | A *ᵥ x ≤ b ∧ 0 ≤ x}` of a linear program in
standard inequality form, whose variables are nonnegative. A polyhedron `{x | A *ᵥ x ≤ b}` with
free (sign-unrestricted) variables is related to it in two directions.

* Nonnegative to free: the feasible region is the free polyhedron `{x | A *ᵥ x ≤ b}` intersected
  with the nonnegative orthant, and it is also the free polyhedron of the stacked system
  `[A; -I] x ≤ [b; 0]` (`LinearProgram.feasible_eq_inter_orthant`,
  `LinearProgram.feasible_eq_stacked`).
* Free to nonnegative: writing each free variable as a difference `x = u - v` of two
  nonnegative variables turns maximising `c ⬝ᵥ x` over `{x | A *ᵥ x ≤ b}` into the linear program
  `splitFree c A b` with `2m` nonnegative variables, constraint matrix `[A, -A]` and objective
  `[c, -c]`. A point `w` is feasible for it exactly when `A *ᵥ splitVar w ≤ b` and `0 ≤ w`
  (`LinearProgram.mem_feasible_splitFree_iff`). The map `w ↦ splitVar w` sends its feasible
  region onto the free polyhedron and preserves objective values
  (`LinearProgram.image_splitVar_feasible_splitFree`, `LinearProgram.objective_splitFree`), so
  feasible optimal solutions correspond: a nonnegative `w` is one exactly when `splitVar w` is one
  of the free program (`LinearProgram.isOptimal_splitFree_iff`), and the positive and negative
  parts of a free optimal solution are one (`LinearProgram.isOptimal_posNegSplit`).
  `LinearProgram.isMaxOn_splitFree_iff` compares objective values only and asserts no
  feasibility.

The feasible region of `splitFree c A b` is never bounded when it is nonempty and `m > 0`
(adding `t` to both `u i` and `v i` keeps a point feasible), so `simplex_algorithm` does not
apply to it directly. This file states no termination or running-time result for any pivoting
method.

## Implementation notes

The declarations live in the namespace of `LinearProgram`, so that they are available with dot
notation on a linear program.

## References

S. Boyd and L. Vandenberghe, *Convex Optimization* (Cambridge University Press, 2004), §4.3.1,
“Converting LPs to standard form”, pp. 147–148, after (4.29): write each free coordinate as the
difference of two nonnegative coordinates. The book also adds slack variables for equality form;
`splitFree` retains inequalities. In the reverse direction, `feasible_eq_stacked` simply writes
`x ≥ 0` as the additional rows `-I x ≤ 0` of the inequality form (4.29).
-/

@[expose] public section

namespace MathlibExt.Geometry.LinearProgrammingWanted
namespace ConvexGeometry
namespace LinearProgram

open Matrix

variable {m n : ℕ}

/-- **Feasible region as an orthant section.** The feasible region of a linear program is the
polyhedron $\{x \mid Ax \le b\}$ in free variables intersected with the nonnegative orthant
$\{x \mid x \ge 0\}$. -/
theorem feasible_eq_inter_orthant (lp : LinearProgram m n) :
    lp.feasible = {x | lp.A *ᵥ x ≤ lp.b} ∩ Set.Ici 0 :=
  rfl

/-- **Feasible region of the stacked system.** The feasible region of a linear program with
constraint matrix $A$ and right-hand side $b$ is the polyhedron in free variables cut out by the
stacked system $\begin{bmatrix} A \\ -I \end{bmatrix} x \le \begin{bmatrix} b \\ 0 \end{bmatrix}$,
whose last rows state $-x_j \le 0$. -/
theorem feasible_eq_stacked (lp : LinearProgram m n) :
    lp.feasible = {x | Matrix.fromRows lp.A (-1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ x ≤
      Sum.elim lp.b 0} := by
  ext x
  simp only [mem_feasible_iff, Set.mem_ofPred_eq, fromRows_mulVec, neg_mulVec, one_mulVec]
  constructor
  · rintro ⟨hA, hx⟩ (i | j)
    · exact hA i
    · simpa using hx j
  · intro h
    exact ⟨fun i => h (Sum.inl i), fun j => by simpa using h (Sum.inr j)⟩

/-- The difference map `w ↦ u - v` from `2m` split variables `w = (u, v)` to `m` free
variables, with `u` the first `m` coordinates of `w` and `v` the last `m`. -/
def splitVar (w : Fin (m + m) → ℝ) : Fin m → ℝ :=
  fun i => w (Fin.castAdd m i) - w (Fin.natAdd m i)

/-- The constraint matrix `[A, -A]` of the split linear program, whose first `m` columns are
those of `A` and last `m` columns those of `-A`. -/
def splitMatrix (A : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin (m + m)) ℝ :=
  Matrix.of fun r => Fin.append (A r) (-A r)

/-- **Split linear program.** Given an objective $c \in \mathbb{R}^m$ and a polyhedron
$\{x \in \mathbb{R}^m \mid Ax \le b\}$ in free variables, the split linear program has $2m$
nonnegative variables $(u, v)$, objective $c \cdot u - c \cdot v$ and constraints
$Au - Av \le b$; it encodes the free problem through the substitution $x = u - v$. -/
def splitFree (c : Fin m → ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) :
    LinearProgram (m + m) n where
  c := Fin.append c (-c)
  b := b
  A := splitMatrix A

/-- Pairing a vector `Fin.append p q` with `w` splits into the pairings with the two halves. -/
private theorem append_dotProduct (p q : Fin m → ℝ) (w : Fin (m + m) → ℝ) :
    Fin.append p q ⬝ᵥ w =
      p ⬝ᵥ (fun i => w (Fin.castAdd m i)) + q ⬝ᵥ (fun i => w (Fin.natAdd m i)) := by
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The split constraint matrix applied to `w` is `A` applied to `splitVar w`. -/
theorem splitMatrix_mulVec (A : Matrix (Fin n) (Fin m) ℝ) (w : Fin (m + m) → ℝ) :
    splitMatrix A *ᵥ w = A *ᵥ splitVar w := by
  ext r
  simp only [mulVec, splitMatrix, of_apply, append_dotProduct]
  simp only [dotProduct, splitVar, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_sub,
    Finset.sum_sub_distrib]
  ring

/-- **Objective of the split linear program.** The objective of the split linear program at
$w = (u, v)$ is $c \cdot (u - v)$, the free objective at `splitVar w`. -/
theorem objective_splitFree (c : Fin m → ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    (w : Fin (m + m) → ℝ) : (splitFree c A b).objective w = c ⬝ᵥ splitVar w := by
  simp only [objective, splitFree]
  rw [append_dotProduct]
  simp only [dotProduct, splitVar, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_sub,
    Finset.sum_sub_distrib]
  ring

/-- **Difference of a concatenation.** The difference map sends the concatenation of $u$ and
$v$ to $u - v$. -/
theorem splitVar_append (u v : Fin m → ℝ) : splitVar (Fin.append u v) = u - v := by
  ext i
  simp only [splitVar, Pi.sub_apply]
  rw [Fin.append_left, Fin.append_right]

/-- The concatenation of two nonnegative vectors is nonnegative. -/
theorem append_nonneg {u v : Fin m → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ Fin.append u v := by
  intro k
  induction k using Fin.addCases with
  | left i => rw [Pi.zero_apply, Fin.append_left]; exact hu i
  | right i => rw [Pi.zero_apply, Fin.append_right]; exact hv i

/-- The positive and negative parts $(\max(x, 0), \max(-x, 0))$ of a free vector $x$, as a
point of the split variables. -/
def posNegSplit (x : Fin m → ℝ) : Fin (m + m) → ℝ :=
  Fin.append (fun i => max (x i) 0) (fun i => max (-x i) 0)

/-- The positive and negative parts of a vector are nonnegative. -/
theorem posNegSplit_nonneg (x : Fin m → ℝ) : 0 ≤ posNegSplit x :=
  append_nonneg (fun i => le_max_right (x i) 0) (fun i => le_max_right (-x i) 0)

/-- A vector is the difference of its positive and negative parts. -/
theorem splitVar_posNegSplit (x : Fin m → ℝ) : splitVar (posNegSplit x) = x := by
  rw [posNegSplit, splitVar_append]
  ext i
  simp only [Pi.sub_apply]
  rcases le_total 0 (x i) with h | h <;> simp [h]

/-- **Feasibility in the split program.** A point $w = (u, v)$ is feasible for the split linear
program exactly when $A(u - v) \le b$ and $w \ge 0$. -/
theorem mem_feasible_splitFree_iff {c : Fin m → ℝ} {A : Matrix (Fin n) (Fin m) ℝ}
    {b : Fin n → ℝ} {w : Fin (m + m) → ℝ} :
    w ∈ (splitFree c A b).feasible ↔ A *ᵥ splitVar w ≤ b ∧ 0 ≤ w := by
  change splitMatrix A *ᵥ w ≤ b ∧ 0 ≤ w ↔ _
  rw [splitMatrix_mulVec]

/-- **Free polyhedron as an image of a standard-form region.** The difference map
$w = (u, v) \mapsto u - v$ maps the feasible region of the split linear program onto the
polyhedron $\{x \mid Ax \le b\}$ in free variables. A free point $x$ is the image of its
positive and negative parts $(\max(x, 0), \max(-x, 0))$. -/
theorem image_splitVar_feasible_splitFree (c : Fin m → ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n → ℝ) : splitVar '' (splitFree c A b).feasible = {x | A *ᵥ x ≤ b} := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_feasible_splitFree_iff.1 hw).1
  · intro hx
    refine ⟨posNegSplit x, mem_feasible_splitFree_iff.2 ⟨?_, posNegSplit_nonneg x⟩,
      splitVar_posNegSplit x⟩
    rw [splitVar_posNegSplit]
    exact hx

/-- **Objective comparison under the split.** No feasible point of the split linear program has a
larger objective value than $w$ exactly when no point of $\{x \mid Ax \le b\}$ has a larger
value of $c \cdot x$ than $u - v$.

This compares values only: `IsMaxOn f s w` does not say that `w` lies in `s`, so neither side
states that `w` or `u - v` is feasible. For feasible optimal solutions use
`isOptimal_splitFree_iff`. -/
theorem isMaxOn_splitFree_iff (c : Fin m → ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    {w : Fin (m + m) → ℝ} :
    IsMaxOn (splitFree c A b).objective (splitFree c A b).feasible w ↔
      IsMaxOn (fun x => c ⬝ᵥ x) {x | A *ᵥ x ≤ b} (splitVar w) := by
  rw [← image_splitVar_feasible_splitFree c A b]
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.forall_mem_image,
    objective_splitFree]

/-- **Optimal solutions correspond.** A nonnegative point $w = (u, v)$ is a feasible optimal
solution of the split linear program exactly when $u - v$ is a feasible optimal solution of
maximising $c \cdot x$ over $\{x \mid Ax \le b\}$. The hypothesis $w \ge 0$ is needed: $u - v$
does not determine it, and a point with a negative coordinate is never feasible for the split
program. -/
theorem isOptimal_splitFree_iff (c : Fin m → ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    {w : Fin (m + m) → ℝ} (hw : 0 ≤ w) :
    (w ∈ (splitFree c A b).feasible ∧
        IsMaxOn (splitFree c A b).objective (splitFree c A b).feasible w) ↔
      (splitVar w ∈ {x | A *ᵥ x ≤ b} ∧
        IsMaxOn (fun x => c ⬝ᵥ x) {x | A *ᵥ x ≤ b} (splitVar w)) := by
  rw [mem_feasible_splitFree_iff, isMaxOn_splitFree_iff]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hw⟩, h.2⟩⟩

/-- **Free optimal solutions lift.** If $x$ is a feasible optimal solution of maximising
$c \cdot x$ over $\{x \mid Ax \le b\}$, its positive and negative parts form a feasible optimal
solution of the split linear program. -/
theorem isOptimal_posNegSplit (c : Fin m → ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    {x : Fin m → ℝ} (hx : x ∈ {y | A *ᵥ y ≤ b})
    (hmax : IsMaxOn (fun y => c ⬝ᵥ y) {y | A *ᵥ y ≤ b} x) :
    posNegSplit x ∈ (splitFree c A b).feasible ∧
      IsMaxOn (splitFree c A b).objective (splitFree c A b).feasible (posNegSplit x) := by
  rw [isOptimal_splitFree_iff c A b (posNegSplit_nonneg x), splitVar_posNegSplit]
  exact ⟨hx, hmax⟩

end LinearProgram
end ConvexGeometry
end MathlibExt.Geometry.LinearProgrammingWanted
