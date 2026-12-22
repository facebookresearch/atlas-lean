/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib

/-! # The integral trace pairing of a quaternion order over the square root of ten -/

namespace MetaMathlibExt
set_option maxRecDepth 32768
open Matrix Finset
private abbrev R :=
  Zsqrtd 10

private def sp {n : ℕ} (v : Fin n → R) :=
  Ideal.span (Set.range v)

private theorem included {m n : ℕ} (v : Fin m → R) (w : Fin n → R) (a : Fin m → Fin n → ℤ)
    (h : ∀ i, v i = ∑ j : Fin n, (a i j : R) * w j) : sp v ≤ sp w := by
  apply Ideal.span_le.mpr; rintro _ ⟨i, rfl⟩; rw [h];
  exact (sp w).sum_mem (fun j _ ↦ (sp w).mul_mem_left _ (Ideal.subset_span ⟨j, rfl⟩))

private def pair (a b : R) :=
  Ideal.span ({ a, b } : Set R)

private def times (u v z : Fin 2 → R) (a : Fin 4 → Fin 2 → ℤ) (b : Fin 2 → Fin 4 → ℤ) :=
  let w := ![u 0 * v 0, u 0 * v 1, u 1 * v 0, u 1 * v 1]
  (∀ i : Fin 4, w i = ∑ j : Fin 2, (a i j : R) * z j) ∧
    (∀ i : Fin 2, z i = ∑ j : Fin 4, (b i j : R) * w j)

private theorem step (u v z : Fin 2 → R) (a : Fin 4 → Fin 2 → ℤ) (b : Fin 2 → Fin 4 → ℤ)
    (h : times u v z a b) : pair (u 0) (u 1) * pair (v 0) (v 1) = pair (z 0) (z 1) := by
  let w := ![u 0 * v 0, u 0 * v 1, u 1 * v 0, u 1 * v 1];
  have e : sp w = sp z := le_antisymm (included w z a h.1) (included z w b h.2)
  have rz : Set.range z = {z 0, z 1} := by
    ext t; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have rw0 : Set.range w = {u 0 * v 0, u 0 * v 1, u 1 * v 0, u 1 * v 1} := by
    ext t
    simp [w, Matrix.range_cons, Matrix.range_empty]; tauto
  simpa only [pair, Ideal.span_pair_mul_span_pair, sp, rw0, rz] using e

private def vp : Fin 2 → R :=
  ![⟨3, 0⟩, ⟨1, 1⟩]

private def vb : Fin 2 → R :=
  ![⟨3, 0⟩, ⟨2, 1⟩]

private def vq : Fin 2 → R :=
  ![⟨2, 0⟩, ⟨0, 1⟩]

private def vthree : Fin 2 → R :=
  ![⟨3, 0⟩, ⟨0, 3⟩]

private theorem eqthree :
    pair (vp 0) (vp 1) * pair (vb 0) (vb 1) = pair (vthree 0) (vthree 1) :=
  step vp vb vthree (![![3, 0], ![2, 1], ![1, 1], ![4, 1]])
    (![![0, 1, -1, 0], ![-1, 2, -1, 0]]) (by unfold times; decide +kernel)

private def vtwo : Fin 2 → R :=
  ![⟨2, 0⟩, ⟨0, 2⟩]

private theorem eqtwo : pair (vq 0) (vq 1) * pair (vq 0) (vq 1) = pair (vtwo 0) (vtwo 1) :=
  step vq vq vtwo (![![2, 0], ![0, 1], ![0, 1], ![5, 0]]) (![![-2, 0, 0, 1], ![0, 1, 0, 0]])
    (by unfold times; decide +kernel)

private def vq4 : Fin 2 → R :=
  ![⟨4, 0⟩, ⟨0, 4⟩]

private theorem eqq4 :
    pair (vtwo 0) (vtwo 1) * pair (vtwo 0) (vtwo 1) = pair (vq4 0) (vq4 1) :=
  step vtwo vtwo vq4 (![![1, 0], ![0, 1], ![0, 1], ![10, 0]])
    (![![1, 0, 0, 0], ![0, 1, 0, 0]]) (by unfold times; decide +kernel)

private def vq5 : Fin 2 → R :=
  ![⟨8, 0⟩, ⟨0, 4⟩]

private theorem eqq5 : pair (vq4 0) (vq4 1) * pair (vq 0) (vq 1) = pair (vq5 0) (vq5 1) :=
  step vq4 vq vq5 (![![1, 0], ![0, 1], ![0, 2], ![5, 0]]) (![![1, 0, 0, 0], ![0, 1, 0, 0]])
    (by unfold times; decide +kernel)

private def vb2 : Fin 2 → R :=
  ![⟨9, 0⟩, ⟨8, 1⟩]

private theorem eqb2 : pair (vb 0) (vb 1) * pair (vb 0) (vb 1) = pair (vb2 0) (vb2 1) :=
  step vb vb vb2 (![![1, 0], ![-2, 3], ![-2, 3], ![-2, 4]])
    (![![7, 12, 0, -9], ![6, 11, 0, -8]]) (by unfold times; decide +kernel)

private def vD : Fin 2 → R :=
  ![⟨72, 0⟩, ⟨32, 4⟩]

private theorem eqD : pair (vq5 0) (vq5 1) * pair (vb2 0) (vb2 1) = pair (vD 0) (vD 1) :=
  step vq5 vb2 vD (![![1, 0], ![0, 2], ![-4, 9], ![-3, 8]])
    (![![9, -9, 2, 0], ![4, -4, 1, 0]]) (by unfold times; decide +kernel)

private def vp2 : Fin 2 → R :=
  ![⟨9, 0⟩, ⟨1, 1⟩]

private theorem eqp2 : pair (vp 0) (vp 1) * pair (vp 0) (vp 1) = pair (vp2 0) (vp2 1) :=
  step vp vp vp2 (![![1, 0], ![0, 3], ![0, 3], ![1, 2]]) (![![10, 6, 0, -9], ![1, 1, 0, -1]])
    (by unfold times; decide +kernel)

private def vp3 : Fin 2 → R :=
  ![⟨27, 0⟩, ⟨19, 1⟩]

private theorem eqp3 : pair (vp2 0) (vp2 1) * pair (vp 0) (vp 1) = pair (vp3 0) (vp3 1) :=
  step vp2 vp vp3 (![![1, 0], ![-6, 9], ![-2, 3], ![-1, 2]])
    (![![10, -30, 108, -27], ![7, -21, 76, -19]]) (by unfold times; decide +kernel)

private def vrhs : Fin 2 → R :=
  ![⟨144, 36⟩, ⟨360, 144⟩]

private theorem eqrhs : pair (vp3 0) (vp3 1) * pair (vD 0) (vD 1) = pair (vrhs 0) (vrhs 1) :=
  step vp3 vD vrhs (![![36, -9], ![11, -2], ![22, -5], ![7, -1]])
    (![![-62, -101, 152, 0], ![-154, -250, 377, 0]]) (by unfold times; decide +kernel)

private theorem collapse (a t : R) : pair a (a * t) = Ideal.span ({ a } : Set R) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro y (rfl | hy)
    · exact Ideal.subset_span (by simp)
    · have e : y = a * t := hy
      rw [e, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · apply Ideal.span_le.mpr; intro y hy; have e : y = a := hy;
    exact Ideal.subset_span (by simp [e])

private theorem mainIdeals :
    let P := pair (vp 0) (vp 1);
    let B := pair (vb 0) (vb 1);
    let Q := pair (vq 0) (vq 1);
    let J := pair (vD 0) (vD 1)
    P * B = Ideal.span ({ 3 } : Set R) ∧
      Q ^ 2 = Ideal.span ({ 2 } : Set R) ∧
        Q ^ 5 * B ^ 2 = J ∧ P ^ 3 * J = Ideal.span ({(⟨144, 36⟩ : R)} : Set R) := by
  intro p b q j
  have h2 : q ^ 2 = pair (vtwo 0) (vtwo 1) := by rw [pow_two]; exact eqtwo
  have h4 : q ^ 4 = pair (vq4 0) (vq4 1) := by
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, h2]; exact eqq4
  have h5 : q ^ 5 = pair (vq5 0) (vq5 1) := by rw [pow_succ, h4]; exact eqq5
  have hb : b ^ 2 = pair (vb2 0) (vb2 1) := by rw [pow_two]; exact eqb2
  have hp : p ^ 2 = pair (vp2 0) (vp2 1) := by rw [pow_two]; exact eqp2
  have h3 : p ^ 3 = pair (vp3 0) (vp3 1) := by rw [pow_succ, hp]; exact eqp3
  refine ⟨eqthree.trans ?_, h2.trans ?_, ?_, ?_⟩
  · exact collapse 3 ⟨0, 1⟩
  · exact collapse 2 ⟨0, 1⟩
  · rw [h5, hb]; exact eqD
  · rw [h3]; exact eqrhs.trans (collapse ⟨144, 36⟩ ⟨0, 1⟩)

private theorem lat (a b : ℤ) :
    (⟨a, b⟩ : R) ∈ pair (vD 0) (vD 1) ↔ ∃ x y : ℤ, a = 72 * x + 32 * y ∧ b = 4 * y := by
  rw [pair, Ideal.mem_span_pair]; constructor
  · rintro ⟨⟨i, j⟩, ⟨k, l⟩, h⟩; have h1 := congrArg Zsqrtd.re h;
    have h2 := congrArg Zsqrtd.im h
    change i * 72 + 10 * j * 0 + (k * 32 + 10 * l * 4) = a at h1;
    change i * 0 + j * 72 + (k * 4 + l * 32) = b at h2
    exact ⟨i - 8 * j - 3 * l, 18 * j + k + 8 * l, by linarith, by linarith⟩
  · rintro ⟨x, y, rfl, rfl⟩; refine ⟨⟨x, 0⟩, ⟨y, 0⟩, ?_⟩;
    apply Zsqrtd.ext <;> change _ + _ = _ <;> dsimp [vD] <;> ring

private def qm (a b : ℚ × ℚ) : ℚ × ℚ :=
  (a.1 * b.1 + 10 * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def basis (i : Fin 2) (k : Fin 4) : ℚ × ℚ :=
  if i = 0 then (1, 0) else if k = 0 then (0, 1) else (2 / 3, 1 / 3)

private def weights : Fin 4 → ℚ × ℚ :=
  ![(2, 0), (-24, -6), (-24, -6), (-18, 0)]

private def traceGram (i j : Fin 8) : ℚ :=
  let a : Fin 4 × Fin 2 := finProdFinEquiv.symm i;
  let b : Fin 4 × Fin 2 := finProdFinEquiv.symm j;
  if a.1 = b.1 then 2 * (qm (weights a.1) (qm (basis a.2 a.1) (basis b.2 b.1))).1 else 0

private def gram : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![4, 0, 0, 0, 0, 0, 0, 0], ![0, 40, 0, 0, 0, 0, 0, 0], ![0, 0, -48, -72, 0, 0, 0, 0],
    ![0, 0, -72, -128, 0, 0, 0, 0], ![0, 0, 0, 0, -48, -72, 0, 0],
    ![0, 0, 0, 0, -72, -128, 0, 0], ![0, 0, 0, 0, 0, 0, -36, -24],
    ![0, 0, 0, 0, 0, 0, -24, -56]]

private def leftB : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 1], ![0, 0, -1, 1, 0, 0, -2, 2],
    ![0, 0, 0, 0, -1, 1, -2, 2], ![0, -1, 5, -5, -5, 5, -10, 10],
    ![0, 0, 2, -3, -15, 15, 0, 0], ![0, 0, 0, 0, -2, 3, -30, 30],
    ![0, 0, 0, 0, 0, 0, -32, 33]]

private def leftInv : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 10, -5, 5, -1, 0, 0, 0], ![0, -24, -3, 15, 0, -1, 0, 0],
    ![0, -26, -2, 15, 0, -1, 0, 0], ![0, -24, 0, -3, 0, 0, 1, 0],
    ![0, -26, 0, -2, 0, 0, 1, 0], ![0, -33, 0, 0, 0, 0, 0, 1], ![0, -32, 0, 0, 0, 0, 0, 1]]

private def rightB : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, -1, 1, -1, 0, 0, 0], ![0, 5, 2, -7, 0, 7, 0, 0],
    ![0, -2, -1, 3, 0, -3, 0, 0], ![0, 5, 0, 2, 0, 0, -7, 0], ![0, -2, 0, -1, 0, 0, 3, 0],
    ![0, 3, 0, 0, 0, 0, 0, -8], ![0, 1, 0, 0, 0, 0, 0, -3]]

private def rightInv : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 3, -8], ![0, 0, -3, -7, 0, 0, 3, -8],
    ![0, 0, 0, 0, -3, -7, 3, -8], ![0, -1, 3, 7, -3, -7, 3, -8], ![0, 0, 1, 2, -3, -7, 0, 0],
    ![0, 0, 0, 0, -1, -2, 3, -8], ![0, 0, 0, 0, 0, 0, 1, -3]]

private def diagV : Fin 8 → ℤ :=
  ![4, 4, 8, 8, 40, 120, 120, 360]

private theorem trOK : ∀ i j : Fin 8, traceGram i j = (gram i j : ℚ) := by decide +kernel

private theorem smith :
    leftB * leftInv = 1 ∧
      leftInv * leftB = 1 ∧
        rightB * rightInv = 1 ∧
          rightInv * rightB = 1 ∧ leftB * gram * rightB = diagonal diagV :=
  by decide +kernel

private def blocks : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![4, 0; 0, 40], !![-48, -72; -72, -128], !![-48, -72; -72, -128], !![-36, -24; -24, -56]]

private theorem determinant : gram.det = 212336640000 := by
  let e : (Fin 2 × Fin 4) ≃ Fin 8 := (Equiv.prodComm _ _).trans finProdFinEquiv
  have h : gram = Matrix.reindex e e (Matrix.blockDiagonal blocks) := by decide +kernel
  rw [h, det_reindex_self, det_blockDiagonal];
  norm_num [Fin.prod_univ_succ, blocks, det_fin_two]

private theorem reps (a b : ℤ) :
    ∃! z : Fin 72 × Fin 4,
      ∃ x y : ℤ, a = (z.1.val : ℤ) + 72 * x + 32 * y ∧ b = (z.2.val : ℤ) + 4 * y := by
  let v : Fin 4 := ⟨(b % 4).toNat, by omega⟩; let t := a - 32 * (b / 4);
  let u : Fin 72 := ⟨(t % 72).toNat, by omega⟩
  have hu : (u.val : ℤ) = t % 72 := by dsimp [u]; omega
  have hv : (v.val : ℤ) = b % 4 := by dsimp [v]; omega
  refine ⟨(u, v), ⟨t / 72, b / 4, ?_, ?_⟩, ?_⟩
  · change a = (u.val : ℤ) + 72 * (t / 72) + 32 * (b / 4); rw [hu]; dsimp [t]; omega
  · change b = (v.val : ℤ) + 4 * (b / 4); omega
  · rintro ⟨i, j⟩ ⟨x, y, ex, ey⟩; change a = (i.val : ℤ) + 72 * x + 32 * y at ex;
    change b = (j.val : ℤ) + 4 * y at ey
    have li := i.isLt; have lj := j.isLt; apply Prod.ext <;> apply Fin.ext
    · change i.val = u.val; dsimp [t] at hu; omega
    · change j.val = v.val; omega

/-- **Trace divisors of the quaternion order over the square root of ten**

Let $s^2=10$, $R=\mathbb Z[s]$, $P=(3,1+s)$, $B=(3,2+s)$ and $Q=(2,s)$.
The reduced discriminant ideal $J=Q^5B^2$ has integral basis $72,32+4s$ and index 288;
$PB=(3)$, $Q^2=(2)$ and $P^3J=(36(4+s))$. The quaternion basis is $1,i,j,k$, with
$i^2=j^2=-3(4+s)$ and $k^2=-9$. Use $1,s$ in the scalar coefficient lattice and
$1,(2+s)/3$ in each pure coefficient lattice. For the absolute trace of the reduced
trace of a product, the diagonal blocks in these bases are
$\begin{pmatrix}4&0\\0&40\end{pmatrix}$,
$\begin{pmatrix}-48&-72\\-72&-128\end{pmatrix}$ twice, and
$\begin{pmatrix}-36&-24\\-24&-56\end{pmatrix}$.
The determinant is $212336640000=40^4\cdot288^2$ and the Smith invariants are
$4,4,8,8,40,120,120,360$. The changes of integral bases have two-sided integral inverses.

Source: John Voight, [Quaternion Algebras](https://jvoight.github.io/quat-book.pdf#page=373),
Example 22.3.26 and (22.3.27), p. 353. The absolute trace and Smith invariants are computed here. -/
public theorem trace_divisors_of_the_quaternion_order_over_root_ten :
    let S := Zsqrtd 10
    let span (a b : S) := Ideal.span ({ a, b } : Set S)
    let P := span 3 ⟨1, 1⟩;
    let B := span 3 ⟨2, 1⟩;
    let Q := span 2 ⟨0, 1⟩;
    let J := span 72 ⟨32, 4⟩
    let mul (a b : ℚ × ℚ) := (a.1 * b.1 + 10 * a.2 * b.2, a.1 * b.2 + a.2 * b.1)
    let v (i : Fin 2) (k : Fin 4) : ℚ × ℚ :=
      if i = 0 then (1, 0) else if k = 0 then (0, 1) else (2 / 3, 1 / 3)
    let weight : Fin 4 → ℚ × ℚ := ![(2, 0), (-24, -6), (-24, -6), (-18, 0)]
    let T (i j : Fin 8) : ℚ :=
      let a : Fin 4 × Fin 2 := finProdFinEquiv.symm i;
      let b : Fin 4 × Fin 2 := finProdFinEquiv.symm j;
      if a.1 = b.1 then 2 * (mul (weight a.1) (mul (v a.2 a.1) (v b.2 b.1))).1 else 0
    P * B = Ideal.span ({ 3 } : Set S) ∧
      Q ^ 2 = Ideal.span ({ 2 } : Set S) ∧
        Q ^ 5 * B ^ 2 = J ∧
          P ^ 3 * J = Ideal.span ({(⟨144, 36⟩ : S)} : Set S) ∧
            (∀ a b : ℤ, (⟨a, b⟩ : S) ∈ J ↔ ∃ x y : ℤ, a = 72 * x + 32 * y ∧ b = 4 * y) ∧
              (∀ a b : ℤ,
                  ∃! z : Fin 72 × Fin 4,
                    ∃ x y : ℤ,
                      a = (z.1.val : ℤ) + 72 * x + 32 * y ∧ b = (z.2.val : ℤ) + 4 * y) ∧
                Fintype.card (Fin 72 × Fin 4) = 288 ∧
                  ∃ G L Li U Ui : Matrix (Fin 8) (Fin 8) ℤ,
                    (∀ i j : Fin 8, T i j = (G i j : ℚ)) ∧
                      G.det = 212336640000 ∧
                        G.det = 40 ^ 4 * 288 ^ 2 ∧
                          L * Li = 1 ∧
                            Li * L = 1 ∧
                              U * Ui = 1 ∧
                                Ui * U = 1 ∧
                                  L * G * U = diagonal ![4, 4, 8, 8, 40, 120, 120, 360] := by
  intro S span p b q j mul v w t; obtain ⟨c, d, e, f⟩ := mainIdeals
  exact
    ⟨c, d, e, f, lat, reps, by decide, gram, leftB, leftInv, rightB, rightInv, trOK,
      determinant, by rw [determinant]; norm_num, smith⟩

end MetaMathlibExt
