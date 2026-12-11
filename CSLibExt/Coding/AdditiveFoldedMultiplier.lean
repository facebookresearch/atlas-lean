/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic

/-!
# Polynomial multipliers on additive-folded jets

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5(d) and first (e), p. 369; the exercise asks for an X-multiplier and an
interpolant for additive-folded blocks over F_p; here a triangular matrix and a nonzero
bounded-degree relation are constructed over an arbitrary field. -/

namespace Cslib.CodingTheory.AdditiveFoldedMultiplier

open Polynomial Matrix Finset Module
open scoped Matrix

variable {F : Type*} [Field F]

/-- **Scaled difference operator.** Over a field $F$, the linear operator $L$ sends $f$ to
$X(f(X+1)-f(X))$ in $F[X]$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5(a),(d), pp. 368–369; the exercise defines L(f)=X(f(X+1)−f(X)) on F_p[X];
here L is defined as a linear operator over any field. -/
@[expose] public noncomputable def forward (F : Type*) [Field F] : Module.End F F[X] :=
  (X : F[X]) • (taylor 1 - LinearMap.id)

private lemma forward_mul (a f : F[X]) :
    forward F (a * f) = forward F a * f + taylor 1 a * forward F f := by
  change X * (taylor 1 (a * f) - a * f) =
    X * (taylor 1 a - a) * f + taylor 1 a * (X * (taylor 1 f - f))
  rw [taylor_mul]; ring

/-- **Iterated difference vector.** For a natural length $k$ and polynomial $f$ over a field,
coordinate $i<k$ is $L^i(f)$, including $f$ itself in coordinate zero if $k>0$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5(d), p. 369; the exercise asks for a matrix taking the m−s+1 iterates of f
to those of Xf over F_p; here jets have arbitrary natural length and start at the zeroth
iterate. -/
@[expose] public noncomputable def jet (k : ℕ) : F[X] →ₗ[F] Fin k → F[X] :=
  LinearMap.pi fun i ↦ forward F ^ i.val

/-- **Row recurrence for the variable multiplier.** Over a field, row zero represents $Xf$.
For the transition from row $i$ to row $i+1$, apply $L$ to each entry in place, then add
a copy of each entry shifted one column right and evaluated at $X+1$. Entries not present
in row zero are zero. Indices $i,j$ start at zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5(d), p. 369; the exercise asks for a matrix taking the m−s+1 iterates of f
to those of Xf over F_p; here the rows are built recursively by applying L and adding the
previous row shifted and evaluated at X+1. -/
@[expose] public noncomputable def row (F : Type*) [Field F] : ℕ → ℕ → F[X]
  | 0, j => if j = 0 then X else 0
  | i + 1, j => forward F (row F i j) + match j with
    | 0 => 0
    | a + 1 => taylor 1 (row F i a)

private lemma row_above {i j : ℕ} (h : i < j) : row F i j = 0 := by
  induction i generalizing j with
  | zero => simp [row, h.ne']
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [row, ih (j := j + 1) (by omega), ih (j := j) (by omega), map_zero, add_zero]

private lemma row_formula (f : F[X]) (i : ℕ) :
    (forward F ^ i) (X * f) = ∑ j ∈ range (i + 1), row F i j * (forward F ^ j) f := by
  induction i with
  | zero => simp [row]
  | succ i ih =>
    let h (j : ℕ) := (forward F ^ j) f
    let b (j : ℕ) := taylor 1 (row F i j) * h (j + 1)
    have hb (j : ℕ) : (match j with
      | 0 => (0 : F[X])
      | l + 1 => taylor 1 (row F i l)) * h j = Nat.casesOn (motive := fun _ ↦ F[X]) j 0 b := by
      cases j <;> simp [b]
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    simp_rw [forward_mul, sum_add_distrib]
    change _ = ∑ j ∈ range (i + 1 + 1), row F (i + 1) j * h j
    simp only [row, add_mul, hb, sum_add_distrib]
    rw [sum_range_succ (fun j ↦ forward F (row F i j) * h j) (i + 1),
      row_above (Nat.lt_succ_self i), map_zero, zero_mul, add_zero,
      sum_range_succ' (fun j ↦ Nat.casesOn (motive := fun _ ↦ F[X]) j 0 b) (i + 1)]
    change _ = _ + ((∑ j ∈ range (i + 1), b j) + 0)
    simp only [add_zero, b, h, pow_succ', mul_apply_eq_comp]

/-- **Polynomial matrix for multiplication by the variable.** For any field $F$ and block
length $k$, take the first $k$ rows and columns of the difference recurrence; each entry
is a polynomial over $F$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5(d), p. 369; the exercise asks for a matrix taking the m−s+1 iterates of f
to those of Xf over F_p; here truncating the recurrence gives a polynomial matrix for any field
and jet length. -/
@[expose] public noncomputable def multiplier (F : Type*) [Field F] (k : ℕ) :
    Matrix (Fin k) (Fin k) F[X] := Matrix.of fun i j ↦ row F i.val j.val

/-- **Multiplication identity and triangularity.** For any field $F$, block length $k$ and
polynomial $f$, the difference vector of $Xf$ is the matrix $T$ times the difference vector
of $f$. Its entries above the diagonal are zero, and its $i$-th diagonal entry is $X+i$ for
$0≤i<k$, with $i$ cast into $F$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5(d), p. 369; the exercise asks for a matrix taking the m−s+1 iterates of f
to those of Xf over F_p; here the matrix identity is proved together with lower triangularity
and diagonal entries X+i (indices from zero). -/
public theorem jet_X_mul (k : ℕ) (f : F[X]) :
    jet k (X * f) = multiplier F k *ᵥ jet k f ∧ (multiplier F k).IsLowerTriangular ∧
      ∀ i : Fin k, multiplier F k i i = X + C (i.val : F) := by
  refine ⟨funext fun i ↦ ?_, fun _ _ h ↦ row_above h, fun i ↦ ?_⟩
  · change (forward F ^ i.val) (X * f) = ∑ j : Fin k, row F i.val j.val * (forward F ^ j.val) f
    rw [row_formula, Fin.sum_univ_eq_sum_range (fun j ↦ row F i.val j * (forward F ^ j) f)]
    apply sum_subset (range_mono i.isLt)
    intro j _ hj
    rw [row_above (by simp only [mem_range] at hj; omega : i.val < j), zero_mul]
  · suffices h : ∀ n, row F n n = X + C (n : F) from h i.val
    intro n
    induction n with
    | zero => simp [row]
    | succ n ih => rw [row, row_above (Nat.lt_succ_self n), map_zero, zero_add, ih, map_add,
        taylor_X, taylor_C, Nat.cast_succ, map_add, C_1]; ring

/-- **Arbitrary polynomial multipliers.** Over a field $F$ and for any natural $k$, evaluate
$A∈F[X]$ at the polynomial matrix $T$ by ordinary matrix addition and multiplication, with
constants acting as scalars. For all $f$, the difference vector of $Af$ is $A(T)$ times the
difference vector of $f$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5(d) and first (e), p. 369; the problem asks for the X-action and uses
polynomial matrices A(T) in interpolation over F_p; here for every field and multiplier A, the
jet of Af equals A(T) applied to the jet of f. -/
public theorem jet_mul (k : ℕ) (A f : F[X]) :
    jet k (A * f) = aeval (multiplier F k) A *ᵥ jet k f := by
  induction A using Polynomial.induction_on with
  | C a =>
    rw [← smul_eq_C_mul, map_smul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
  | add a b ha hb => rw [add_mul, map_add, map_add, add_mulVec, ha, hb]
  | monomial n a ih =>
    have heq : C a * X ^ (n + 1) * f = X * (C a * X ^ n * f) := by ring
    have h : aeval (multiplier F k) (C a * X ^ (n + 1)) =
        multiplier F k * aeval (multiplier F k) (C a * X ^ n) := by
      rw [show C a * X ^ (n + 1) = X * (C a * X ^ n) by ring, map_mul, aeval_X]
    rw [heq, (jet_X_mul (F := F) k _).1, ih, mulVec_mulVec, h]

/-- **Multiplier evaluated at a block point.** Over a field $F$, let $k$ be the jet length
and $x∈F$ the block point. Send $A∈F[X]$ to the scalar matrix obtained by evaluating every
entry of $A(T)$ at $x$, where $T$ is the $k$-row variable multiplier. This is an algebra map.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5, first (e), Eq. (17.21), p. 369; the problem evaluates A_j(T) at
prime-field block points in its window equations; here entrywise specialization at any field
point is expressed as an algebra map. -/
@[expose] public noncomputable def atPoint (k : ℕ) (x : F) :
    F[X] →ₐ[F] Matrix (Fin k) (Fin k) F :=
  (aeval x).mapMatrix.comp (aeval (multiplier F k))

private noncomputable def checks {s N k D : ℕ} (x : Fin N → F)
    (v : Fin N → Fin s → Fin k → F) :
    (Fin s → degreeLT F (D + 1)) →ₗ[F] (Fin N → Fin k → F) where
  toFun A i := ∑ j, atPoint k (x i) (A j).val *ᵥ v i j
  map_add' A B := by
    funext i
    change (∑ j, atPoint k (x i) ((A j).val + (B j).val) *ᵥ v i j) = _
    simp only [map_add, add_mulVec, sum_add_distrib]; rfl
  map_smul' r A := by
    funext i
    change (∑ j, atPoint k (x i) (r • (A j).val) *ᵥ v i j) = _
    simp only [map_smul, smul_mulVec, ← Finset.smul_sum]; rfl

private lemma exists_relation {N s k : ℕ} (hs : 0 < s) (x : Fin N → F)
    (v : Fin N → Fin s → Fin k → F) :
    let D := N * k / s
    ∃ A : Fin s → F[X], A ≠ 0 ∧ (∀ j, (A j).degree ≤ D) ∧
      ∀ i, (∑ j, atPoint k (x i) (A j) *ᵥ v i j) = 0 := by
  intro D
  let M := checks (D := D) x v
  have hdim : finrank F (Fin s → degreeLT F (D + 1)) = s * (D + 1) := by
    rw [Module.finrank_pi_fintype]; simp only [finrank_eq_card_basis (degreeLT.basis F _),
      Fintype.card_fin, sum_const, card_univ, Nat.nsmul_eq_mul]
  have hcod : finrank F (Fin N → Fin k → F) = N * k := by
    rw [Module.finrank_pi_fintype]; simp
  have hni : ¬Function.Injective M := fun hi ↦ (Nat.lt_mul_div_succ (N * k) hs).not_ge
    (hdim ▸ hcod ▸ LinearMap.finrank_le_finrank_of_injective hi)
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hni
  let P := a - b
  have hker : M P = 0 := by rw [show P = a - b from rfl, map_sub, hab, sub_self]
  refine ⟨fun j ↦ (P j).val, ?_, fun j ↦ ?_, congrFun hker⟩
  · intro he
    apply hne
    apply sub_eq_zero.mp
    exact funext fun j ↦ Subtype.ext (congrFun he j)
  · by_cases hz : (P j).val = 0
    · change (P j).val.degree ≤ _
      rw [hz, degree_zero]; exact bot_le
    · change (P j).val.degree ≤ _
      apply natDegree_le_iff_degree_le.mp
      have h := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp (P j).property)
      omega

/-- **Nonzero interpolating relation for all received blocks.** Let $F$ be a field, $N$ the
number of blocks, $m$ their width, and $1≤s≤m$. Put $k=m-s+1$ (here $m-s≥0$) and
$D=\lfloor Nk/s\rfloor$. For arbitrary points $x_i∈F$ and received difference coordinates
$w_{i,0},\ldots,w_{i,m-1}$, there exist $s$ polynomials $A_j$ of degree at most $D$, not all
zero. In each block, apply $A_j(T)(x_i)$ to the length-$k$ window starting at $j$. The sum
of the resulting vectors is zero. No independence of the equations or of windows is assumed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5, first (e), Eq. (17.21), p. 369; the problem evaluates A_j(T) at
prime-field block points in its window equations; the requested D=⌊N(m−s+1)/s⌋ is proved
sufficient over any field for arbitrary points and windows, including s=m. -/
public theorem exists_interpolant {N m s : ℕ} (hs : 0 < s) (hsm : s ≤ m) (x : Fin N → F)
    (w : Fin N → Fin m → F) :
    let k := m - s + 1
    let D := N * k / s
    ∃ A : Fin s → F[X], A ≠ 0 ∧ (∀ j, (A j).degree ≤ D) ∧ ∀ i,
      (∑ j, atPoint k (x i) (A j) *ᵥ fun l ↦ w i ⟨j.val + l.val, by
        have := j.isLt; have := l.isLt; dsimp [k] at *; omega⟩) = 0 :=
  exists_relation hs x _

end Cslib.CodingTheory.AdditiveFoldedMultiplier
