/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

/-!
# Fourth moments of multilinear tests under mixed input laws

Inputs are functions of independent uniform draws from one finite nonempty set, with possibly
different laws at different positions. When every input has vanishing first and third moments
and a fourth moment at most $B$ times its squared second moment, a real multilinear polynomial
of degree at most $k$ has fourth moment at most $\max(B,9)^k$ times its squared second moment.
This generalizes `BooleanCube.bonami_lemma`, which covers uniform $\pm1$ bits.

## Main statements

* `MathlibExt.Complexity.mixed_input_bonami`: the second-moment identity and the fourth-moment
  bound.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, May 2021 arXiv edition, Corollary 9.6 and
  equations (9.1)–(9.2), pp. 250–251.
-/

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Real

private lemma split_exp {R : Type*} [Fintype R] {n} (F : (Fin (n + 1) → R) → ℝ) :
    (𝔼 x, F x) = 𝔼 a : R, 𝔼 y : Fin n → R, F (Fin.cons a y) := by
  rw [← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv (fun _ => R)) _ F (fun _ => rfl)).symm

private def poly {n : ℕ} (c : Finset (Fin n) → ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ S, c S * ∏ i ∈ S, v i

private def left {n} (S : Finset (Fin n)) := S.map (Fin.succEmb n)

private def right {n} (S : Finset (Fin n)) := insert 0 (left S)

private lemma divide {n} (f : Finset (Fin (n + 1)) → ℝ) :
    (∑ T, f T) = (∑ S : Finset (Fin n), f (left S)) + ∑ S : Finset (Fin n), f (right S) := by
  classical
  let e : Bool × Finset (Fin n) ≃ Finset (Fin (n + 1)) :=
    { toFun := fun p => if p.1 then right p.2 else left p.2
      invFun := fun T => (decide (0 ∈ T), univ.filter fun i => i.succ ∈ T)
      left_inv := by
        rintro ⟨b, S⟩
        cases b <;> simp [right, left, Fin.succ_ne_zero]
      right_inv := by
        intro S
        ext j
        refine Fin.cases ?_ (fun i => ?_) j <;>
          by_cases h : (0 : Fin (n + 1)) ∈ S <;> simp [h, right, left, Fin.succ_ne_zero] }
  rw [← e.sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [e, add_comm]

private lemma decomp {n} (c : Finset (Fin (n + 1)) → ℝ) (v : Fin (n + 1) → ℝ) :
    poly c v = poly (c ∘ left) (v ∘ Fin.succ) + v 0 * poly (c ∘ right) (v ∘ Fin.succ) := by
  rw [poly, divide]
  dsimp only [poly, Function.comp_apply]
  rw [mul_sum]
  congr 1
  · simp [left, prod_map]
  · apply sum_congr rfl
    intro S _
    simp [right, left, Fin.succ_ne_zero, prod_insert]
    ring

/-- **Fourth moments of multilinear tests under independent, nonidentical inputs.**
This is the special case of the cited Corollary 9.6 for inputs that are functions of
independent uniform draws from one finite nonempty set $R$ (finitely supported laws with
rational weights): the input at position $i$ is $X_i(r_i)$, with $r$ uniform on $R^n$. At each
position the first and third moments vanish, the second moment is $v_i$, and the fourth is at
most $Bv_i^2$, where $B\ge0$. Let $F=\sum_S c_S\prod_{i\in S}X_i(r_i)$ with $c_S=0$ whenever
$|S|>k$. Then $\mathbb E F^2=\sum_S c_S^2\prod_{i\in S}v_i$ and
$\mathbb E F^4\le\max(B,9)^k(\mathbb E F^2)^2$. Zero variances are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Corollary 9.6 and equations (9.1)–(9.2), pp. 250–251. The corollary gives
the fourth-moment bound for arbitrary independent, possibly nonidentical inputs; the
restriction to finite uniform seeds belongs to this formalization, and the general corollary is
not formalized here. The second-moment identity for general variances $v_i$ is derived here
(equation (9.2) covers unit variances). -/
theorem mixed_input_bonami {R : Type*} [Fintype R] [Nonempty R] (n k : ℕ) (X : Fin n → R → ℝ)
    (c : Finset (Fin n) → ℝ) (deg : ∀ S, k < S.card → c S = 0) (B : ℝ) (bp : 0 ≤ B)
    (m1 : ∀ i, (𝔼 r, X i r) = 0) (m3 : ∀ i, (𝔼 r, X i r ^ 3) = 0)
    (m4 : ∀ i, (𝔼 r, X i r ^ 4) ≤ B * (𝔼 r, X i r ^ 2) ^ 2) :
    let v := fun i => 𝔼 r, X i r ^ 2
    let F := fun r : Fin n → R => ∑ S, c S * ∏ i ∈ S, X i (r i)
    (𝔼 r, F r ^ 2) = (∑ S, c S ^ 2 * ∏ i ∈ S, v i) ∧
      (𝔼 r, F r ^ 4) ≤ (max B 9) ^ k * (𝔼 r, F r ^ 2) ^ 2 := by
  classical
  let D := sqrt (max B 9)
  have dpos : 3 ≤ D := le_sqrt_of_sq_le (by norm_num)
  have ds : D ^ 2 = max B 9 := sq_sqrt (bp.trans (le_max_left ..))
  let energy {m : ℕ} (a : Finset (Fin m) → ℝ) (w : Fin m → ℝ) := ∑ S, a S ^ 2 * ∏ i ∈ S, w i
  intro v F
  have strong (m : ℕ) (Z : Fin m → R → ℝ) (a : Finset (Fin m) → ℝ)
      (h1 : ∀ i, (𝔼 r, Z i r) = 0) (h3 : ∀ i, (𝔼 r, Z i r ^ 3) = 0)
      (h4 : ∀ i, (𝔼 r, Z i r ^ 4) ≤ B * (𝔼 r, Z i r ^ 2) ^ 2) :
      let w := fun i => 𝔼 r, Z i r ^ 2
      let f := fun r : Fin m → R => poly a (fun i => Z i (r i))
      (𝔼 r, f r ^ 2) = energy a w ∧ (𝔼 r, f r ^ 4) ≤ (energy a (fun i => D * w i)) ^ 2 := by
    induction m with
    | zero => simp [poly, energy, show (default : Finset (Fin 0)) = ∅ by rfl, ← pow_mul]
    | succ m ih =>
      intro w f
      let u (r : Fin m → R) := poly (a ∘ left) (fun i => Z i.succ (r i))
      let g (r : Fin m → R) := poly (a ∘ right) (fun i => Z i.succ (r i))
      let A := energy (a ∘ left) (fun i => D * w i.succ)
      let C := energy (a ∘ right) (fun i => D * w i.succ)
      have H (b) := ih (Z ∘ Fin.succ) b (fun i => h1 i.succ) (fun i => h3 i.succ)
        (fun i => h4 i.succ)
      have U4 : (𝔼 r, u r ^ 4) ≤ A ^ 2 := (H (a ∘ left)).2
      have G4 : (𝔼 r, g r ^ 4) ≤ C ^ 2 := (H (a ∘ right)).2
      have w0 i : 0 ≤ w i := expect_nonneg fun _ _ => sq_nonneg _
      have pos (b : Finset (Fin m) → ℝ) : 0 ≤ energy b (fun i => D * w i.succ) :=
        sum_nonneg fun S _ =>
          mul_nonneg (sq_nonneg _) (prod_nonneg fun i _ => mul_nonneg (by linarith) (w0 _))
      have cross : (𝔼 r, u r ^ 2 * g r ^ 2) ≤ A * C := by
        have cs := expect_mul_sq_le_sq_mul_sq univ (fun r => u r ^ 2) (fun r => g r ^ 2)
        simp_rw [← pow_mul] at cs
        norm_num at cs
        have L := mul_le_mul U4 G4 (expect_nonneg fun _ _ => (by positivity)) (sq_nonneg _)
        exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (pos _) (pos _))
          (cs.trans (L.trans_eq (by ring)))
      have ev r s : f (Fin.cons s r) = u r + Z 0 s * g r := decomp ..
      have en (v : Fin (m + 1) → ℝ) : energy a v =
          energy (a ∘ left) (v ∘ Fin.succ) + v 0 * energy (a ∘ right) (v ∘ Fin.succ) :=
        decomp (fun S => a S ^ 2) v
      have s2 r : (𝔼 s, (u r + Z 0 s * g r) ^ 2) = u r ^ 2 + w 0 * g r ^ 2 := by
        have e s : (u r + Z 0 s * g r) ^ 2 =
            (u r) ^ 2 + (2 * u r * g r) * Z 0 s + g r ^ 2 * Z 0 s ^ 2 := by ring
        simp only [e, expect_add_distrib, Fintype.expect_const,
          ← mul_expect, h1, mul_zero, add_zero, w]
        ring
      have s4 r : (𝔼 s, (u r + Z 0 s * g r) ^ 4) =
          u r ^ 4 + 6 * w 0 * (u r ^ 2 * g r ^ 2) + (𝔼 s, Z 0 s ^ 4) * g r ^ 4 := by
        have e s : (u r + Z 0 s * g r) ^ 4 = u r ^ 4 + (4 * u r ^ 3 * g r) * Z 0 s +
            (6 * u r ^ 2 * g r ^ 2) * Z 0 s ^ 2 + (4 * u r * g r ^ 3) * Z 0 s ^ 3 +
            g r ^ 4 * Z 0 s ^ 4 := by ring
        simp only [e, expect_add_distrib, Fintype.expect_const,
          ← mul_expect, h1, h3, mul_zero, add_zero, w]
        ring
      constructor
      · rw [split_exp, expect_comm]
        simp only [ev, s2, expect_add_distrib, ← mul_expect]
        rw [en]
        exact congrArg₂ (· + ·) (H (a ∘ left)).1 (congrArg (w 0 * ·) (H (a ∘ right)).1)
      · rw [split_exp, expect_comm]
        simp only [ev, s4, expect_add_distrib, ← mul_expect]
        rw [en]
        change _ ≤ (A + D * w 0 * C) ^ 2
        have G0 : 0 ≤ 𝔼 r, g r ^ 4 := expect_nonneg fun _ _ => by positivity
        have M : (𝔼 s, Z 0 s ^ 4) * (𝔼 r, g r ^ 4) ≤ (B * w 0 ^ 2) * C ^ 2 :=
          mul_le_mul (h4 0) G4 G0 (mul_nonneg bp (sq_nonneg _))
        have ac : 0 ≤ A * C := mul_nonneg (pos _) (pos _)
        nlinarith only [U4, M,
          mul_le_mul_of_nonneg_left cross (show 0 ≤ 6 * w 0 by linarith [w0 0]),
          mul_nonneg (mul_nonneg (w0 0) ac) (show 0 ≤ 2 * D - 6 by linarith),
          mul_nonneg (show 0 ≤ D ^ 2 - B by rw [ds]; exact sub_nonneg.mpr (le_max_left ..))
            (sq_nonneg (w 0 * C))]
  have Z := strong n X c m1 m3 m4
  refine ⟨Z.1, Z.2.trans ?_⟩
  have h : energy c (fun i => D * v i) ≤ D ^ k * energy c v := by
    rw [show D ^ k * energy c v = ∑ S, D ^ k * (c S ^ 2 * ∏ i ∈ S, v i) by
      dsimp only [energy]
      rw [mul_sum]]
    apply sum_le_sum
    intro S _
    rw [prod_mul_distrib, prod_const]
    by_cases le : S.card ≤ k
    · have b := pow_le_pow_right₀ (show 1 ≤ D by linarith) le
      have p : 0 ≤ ∏ i ∈ S, v i := prod_nonneg fun i _ =>
        expect_nonneg fun _ _ => sq_nonneg _
      nlinarith only [mul_le_mul_of_nonneg_right b (mul_nonneg (sq_nonneg (c S)) p)]
    · simp [deg S (lt_of_not_ge le)]
  have exact2 : (𝔼 r, F r ^ 2) = energy c v := Z.1
  rw [exact2]
  rw [← ds]
  have pos : 0 ≤ energy c (fun i => D * v i) := sum_nonneg fun S _ =>
    mul_nonneg (sq_nonneg _) (prod_nonneg fun _ _ => mul_nonneg (by linarith)
      (expect_nonneg fun _ _ => sq_nonneg _))
  change energy c (fun i => D * v i) ^ 2 ≤ (D ^ 2) ^ k * energy c v ^ 2
  simpa [mul_pow, ← pow_mul, Nat.mul_comm] using pow_le_pow_left₀ pos h 2

end MathlibExt.Complexity
