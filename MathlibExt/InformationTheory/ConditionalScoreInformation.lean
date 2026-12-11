/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset

private lemma kl {A : Type*} [Fintype A] (p q : A → ℝ) (pp : ∀ i, 0 < p i) (qp : ∀ i, 0 < q i)
    (pn : ∑ i, p i = 1) (qn : ∑ i, q i = 1) :
    0 ≤ ∑ i, p i*log (p i/q i) ∧ ((∑ i, p i*log (p i/q i)) = 0 ↔ p=q) := by
  have nn i := mul_nonneg (qp i).le (klFun_nonneg (div_pos (pp i) (qp i)).le)
  have e i : q i*klFun (p i/q i) = p i*log (p i/q i)-p i+q i := by
    dsimp [klFun]; field_simp [(qp i).ne']; ring
  have id : (∑ i, q i*klFun (p i/q i)) = ∑ i, p i*log (p i/q i) := by
    simp_rw [e,sum_add_distrib,sum_sub_distrib,pn,qn]; ring
  rw [← id]; refine ⟨sum_nonneg (fun i _ => nn i),?_⟩
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => nn i)]; constructor
  · intro h; funext i
    exact (div_eq_one_iff_eq (qp i).ne').mp
      ((klFun_eq_zero_iff (div_pos (pp i) (qp i)).le).mp
        ((mul_eq_zero.mp (h i (mem_univ _))).resolve_left (qp i).ne'))
  · rintro rfl i _; simp [(pp i).ne',klFun_one]

/-- **Row normalization strengthens a variational bound on mutual information.**
Let $p$ be a strictly positive finite input law, $W$ a strictly positive finite channel and
$q=pW$ its output law. For a real score $g(x,y)$ put $Z_x=E_q e^{g(x,Y)}$ and $Z=E_pZ_X$.
Then $E_{pW}g-\log Z\le E_{pW}g-E_p\log Z_X\le I(X;Y)$ in nats. The first inequality is
an equality precisely for constant row normalizers. The second is an equality precisely
when tilting $q$ separately by each score row gives that channel row. In particular the score
$\log(W(y\mid x)/q_y)$ attains the upper bound. Both alphabets are finite and nonempty.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §4.7, (4.26)–(4.27), p. 82, gives the global and row-normalized bounds. The
proof of Theorem 4.6, p. 72, identifies the divergence to the tilted law. Here the two equality
conditions are proved for positive finite laws: constant row normalizers for the first bound and
exact recovery of each channel row for the second.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem conditional_score_information {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (p : X → ℝ) (W g : X → Y → ℝ) (hp : ∀ x, 0 < p x)
    (hw : ∀ x y, 0 < W x y) (pn : ∑ x, p x = 1) (wn : ∀ x, ∑ y, W x y = 1) :
    let q := fun y => ∑ x, p x*W x y
    let z := fun x => ∑ y, q y*exp (g x y)
    let Z := ∑ x, p x*z x
    let R := fun x y => q y*exp (g x y)/z x
    let E := fun h : X → Y → ℝ => ∑ x, p x*∑ y, W x y*h x y
    let I := E (fun x y => log (W x y/q y))
    let global := E g-log Z
    let localScore := E g-∑ x, p x*log (z x)
    global ≤ localScore ∧ (global=localScore ↔ ∀ x, z x=Z) ∧ localScore ≤ I ∧
      (localScore=I ↔ W=R) ∧ (∀ x, (∑ y, q y*exp (log (W x y/q y)))=1) := by
  intro q z Z R E I G L
  have qp y : 0<q y := sum_pos (fun x _ => mul_pos (hp x) (hw x y)) univ_nonempty
  have zp x : 0<z x := sum_pos (fun y _ => mul_pos (qp y) (exp_pos _)) univ_nonempty
  have Zp : 0<Z := sum_pos (fun x _ => mul_pos (hp x) (zp x)) univ_nonempty
  let s := fun x => p x*z x/Z
  have sp x : 0<s x := div_pos (mul_pos (hp x) (zp x)) Zp
  have sn : ∑ x, s x=1 := by dsimp only [s]; rw [← sum_div,div_self Zp.ne']
  have rp x y : 0<R x y := div_pos (mul_pos (qp y) (exp_pos _)) (zp x)
  have rn x : ∑ y, R x y=1 := by dsimp only [R]; rw [← sum_div,div_self (zp x).ne']
  have first : L-G = ∑ x, p x*log (p x/s x) := by
    have e x : log (p x/s x) = log Z-log (z x) := by
      dsimp only [s]
      rw [div_div_eq_mul_div,log_div (mul_pos (hp x) Zp).ne' (mul_pos (hp x) (zp x)).ne',
        log_mul (hp x).ne' Zp.ne',log_mul (hp x).ne' (zp x).ne']; ring
    dsimp only [L,G]; simp_rw [e,mul_sub,sum_sub_distrib,← sum_mul,pn]; ring
  have row x : (∑ y, W x y*log (W x y/q y))-(∑ y, W x y*g x y)+log (z x) =
      ∑ y, W x y*log (W x y/R x y) := by
    have e y : log (W x y/R x y) = log (W x y/q y)-g x y+log (z x) := by
      rw [log_div (hw x y).ne' (rp x y).ne',log_div (hw x y).ne' (qp y).ne']; dsimp only [R]
      rw [log_div (mul_pos (qp y) (exp_pos _)).ne' (zp x).ne',
        log_mul (qp y).ne' (exp_pos _).ne',log_exp]; ring
    simp_rw [e,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,wn,one_mul]
  have second : I-L = ∑ x, p x*∑ y, W x y*log (W x y/R x y) := by
    simp_rw [← row,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]; dsimp [I,L,E]; ring
  have A := kl p s hp sp pn sn; have B x := kl (W x) (R x) (hw x) (rp x) (wn x) (rn x)
  have nn x := mul_nonneg (hp x).le (B x).1
  refine ⟨by linarith [A.1],?_,by linarith [sum_nonneg (s := univ) (fun x _ => nn x)],?_,?_⟩
  · constructor
    · intro h x; have he := congrFun (A.2.mp (by linarith)) x
      have eq := (eq_div_iff Zp.ne').mp he; exact (mul_left_cancel₀ (hp x).ne' eq).symm
    · intro h; have e : p=s := by funext x; dsimp [s]; rw [h,mul_div_cancel_right₀ _ Zp.ne']
      linarith [A.2.mpr e]
  · constructor
    · intro h; have z0 : (∑ x, p x*∑ y, W x y*log (W x y/R x y))=0 := by linarith
      funext x; have h0 := (sum_eq_zero_iff_of_nonneg (fun x _ => nn x)).mp z0 x (mem_univ _)
      exact (B x).2.mp ((mul_eq_zero.mp h0).resolve_left (hp x).ne')
    · intro h; have e x := (B x).2.mpr (congrFun h x)
      simp_rw [e,mul_zero,sum_const_zero] at second; linarith
  · intro x; simpa only [exp_log (div_pos (hw x _) (qp _)),mul_div_cancel₀ _ (qp _).ne'] using wn x

end InformationTheory
