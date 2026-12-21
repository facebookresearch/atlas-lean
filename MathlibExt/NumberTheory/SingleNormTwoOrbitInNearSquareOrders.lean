/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.Tactic

/-! # A single orbit for the norm-two conics with radicand two below a square -/

namespace MetaMathlibExt
private abbrev R (m : ℤ) := Zsqrtd (m^2-2)
private def h (m : ℤ) : R m := ⟨m,1⟩
private def u (m : ℤ) : (R m)ˣ := Units.mkOfMulEqOne ⟨m^2-1,m⟩ ⟨m^2-1,-m⟩ (by
  apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring)
private def signed {m : ℤ} (s : Bool) (z : R m) := if s then -z else z
private abbrev emit (m : ℤ) (p : Bool × ℤ) := signed p.1 (h m)*(u m^p.2).val
private lemma norms (m k : ℤ) : (u m^k).val.norm=1 := by
  have Hp (v : (R m)ˣ) (H : v.val.norm=1) (n : ℕ) : (v^n).val.norm=1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ v n,Units.val_mul,Zsqrtd.norm_mul,ih,H,one_mul]
  cases k with
  | ofNat n => exact Hp _ (by change (m^2-1)*(m^2-1)-(m^2-2)*m*m=1; ring) n
  | negSucc n =>
    rw [zpow_negSucc,← inv_pow]; apply Hp; change (m^2-1)*(m^2-1)-(m^2-2)*(-m)*(-m)=1; ring
private lemma flip (m : ℤ) : h m*(u m)⁻¹.val=(⟨m,-1⟩:R m) := by
  apply Zsqrtd.ext
  · change m*(m^2-1)+(m^2-2)*1*(-m)=m; ring
  · change m*(-m)+1*(m^2-1)= -1; ring
private lemma sur (m : ℤ) (M : 2 ≤ m) (z : R m) (N : z.norm = 2) : ∃ p, emit m p=z := by
  classical
  let W (k : ℤ) := z*(u m^k).val; let P (b : ℕ) := ∃ k : ℤ, (W k).im.natAbs=b
  have ex : ∃ n, P n := ⟨_,0,rfl⟩; obtain ⟨k,K⟩ := Nat.find_spec ex; let w := W k
  have eq : w.re^2-(m^2-2)*w.im^2=2 := by
    have H : w.norm=2 := by rw [show w=z*(u m^k).val from rfl,Zsqrtd.norm_mul,norms,N,mul_one]
    simpa only [Zsqrtd.norm_def,pow_two,mul_assoc] using H
  have min (t : ℤ) : |w.im|≤|(W t).im| := by
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs]; exact_mod_cast K.trans_le (Nat.find_min' ex
      (show P (W t).im.natAbs from ⟨t,rfl⟩))
  have plus : (W (k+1)).im=(m^2-1)*w.im+m*w.re := by
    dsimp only [W]; rw [zpow_add,zpow_one,Units.val_mul,← mul_assoc]; change _*m+_*(m^2-1)=_; ring
  have minus : (W (k-1)).im=(m^2-1)*w.im-m*w.re := by
    dsimp only [W]; rw [zpow_sub,zpow_one,Units.val_mul,← mul_assoc]
    change _*(-m)+_*(m^2-1)=_; ring
  have d : 0<m^2-2 := by nlinarith [sq_nonneg (m-2)]
  have bound : |w.im|≤1 := by
    by_contra! D; let X := |w.re|; let Y := |w.im|
    have e : X^2-(m^2-2)*Y^2=2 := by simpa only [X,Y,sq_abs] using eq
    have hx : 0≤X := abs_nonneg _; have hy : 1<Y := D
    have hh : 1<Y^2 := by nlinarith [sq_nonneg (Y-2)]
    have lo : (m^2-2)*Y<m*X := (sq_lt_sq₀ (by positivity) (by positivity)).mp (by
      nlinarith only [congrArg (m^2*·) e,mul_pos d (sq_pos_of_pos (by omega : 0<Y)),
        sq_pos_of_pos (by omega : 0<m)])
    have hi : m*X<m^2*Y := (sq_lt_sq₀ (by positivity) (by positivity)).mp (by
      nlinarith only [congrArg (m^2*·) e,mul_pos (sq_pos_of_pos (by omega : 0<m))
        (by omega : 0<Y^2-1)])
    have mi := min (k-1); have pl := min (k+1); rw [minus] at mi; rw [plus] at pl
    dsimp only [X,Y] at lo hi; rw [le_abs] at mi pl
    rcases le_total 0 w.re with ex|ex <;> rcases le_total 0 w.im with ey|ey <;>
      simp only [abs_of_nonneg,abs_of_nonpos,ex,ey] at * <;> rcases mi with mi|mi <;>
      rcases pl with pl|pl <;>
      nlinarith only [lo,hi,mi,pl,ex,ey,mul_nonneg (by omega : 0≤m) (abs_nonneg w.re)]
  have y0 : w.im≠0 := by
    intro Z; rw [Z] at eq; norm_num at eq
    rcases le_or_gt w.re (-2) with t|t
    · nlinarith [sq_nonneg (w.re+2)]
    · rcases le_or_gt 2 w.re with h|h
      · nlinarith [sq_nonneg (w.re-2)]
      · interval_cases q : w.re <;> omega
  have ys : w.im=1 ∨ w.im= -1 := by rw [abs_le] at bound; omega
  have xs : w.re=m ∨ w.re= -m := sq_eq_sq_iff_eq_or_eq_neg.mp
    (by rcases ys with y|y <;> rw [y] at eq <;> nlinarith only [eq])
  have rep : ∃ (s : Bool) (t : ℤ), signed s (h m)*(u m^t).val=w := by
    rcases xs with X|X <;> rcases ys with Y|Y
    · exact ⟨false,0,by simpa [signed,h] using (Zsqrtd.ext X Y).symm⟩
    · exact ⟨false,-1,by
      rw [zpow_neg_one]; change h m*(u m)⁻¹.val=_; rw [flip]
      exact (Zsqrtd.ext X Y).symm⟩
    · exact ⟨true,-1,by
      rw [zpow_neg_one]; change -(h m)*(u m)⁻¹.val=_; rw [neg_mul,flip]
      exact (Zsqrtd.ext X Y).symm⟩
    · exact ⟨true,0,by
      simp only [zpow_ofNat,pow_zero,Units.val_one,mul_one]
      exact (Zsqrtd.ext X Y).symm⟩
  obtain ⟨s,t,H⟩ := rep; refine ⟨(s,t-k),?_⟩
  change signed s (h m)*(u m^(t-k)).val=z; rw [zpow_sub,Units.val_mul,← mul_assoc,H]
  change z*(u m^k).val*_=_; rw [mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
private lemma inj (m : ℤ) (M : 2 ≤ m) : Function.Injective (emit m) := by
  let f := Zsqrtd.toReal (d:=m^2-2) (by nlinarith [sq_nonneg (m-2)])
  have big : 1<f (u m).val := by
    rw [Zsqrtd.toReal_apply]; change 1<((m^2-1:ℤ):ℝ)+m*Real.sqrt _; push_cast
    have mm : (2:ℝ)≤m := by exact_mod_cast M
    nlinarith [sq_nonneg ((m:ℝ)-2),mul_nonneg (by linarith : 0≤(m:ℝ))
      (Real.sqrt_nonneg ((m:ℝ)^2-2))]
  have pos : 0<f (h m) := by rw [Zsqrtd.toReal_apply]; dsimp [h]; push_cast; positivity
  have v (k : ℤ) : f ((u m^k).val)=(f (u m).val)^k := by
    calc _ = ((Units.map f.toMonoidHom (u m^k)).val) := rfl
         _ = _ := by rw [map_zpow,Units.val_zpow_eq_zpow_val]; rfl
  rintro ⟨s,k⟩ ⟨t,l⟩ E; have J := congrArg f E
  change f (signed s (h m)*_)=f (signed t (h m)*_) at J; rw [map_mul,map_mul,v,v] at J
  have P := zpow_pos (lt_trans zero_lt_one big) k; have Q := zpow_pos (lt_trans zero_lt_one big) l
  cases s <;> cases t <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,map_neg] at J
  all_goals first | exact (False.elim (by nlinarith only [J,mul_pos pos P,mul_pos pos Q]))
                  | congr 2; apply (zpow_right_strictMono₀ big).injective; nlinarith [J]
private lemma positive (m : ℤ) (M : 2 ≤ m) (k : ℤ) :
    0<(h m*(u m^k).val).re ∧ (0<(h m*(u m^k).val).im ↔ 0≤k) := by
  have C : 0<m^2-2 := by nlinarith [sq_nonneg (m-2)]
  have D : 0<m^2-1 := by omega
  have pow (b : Bool) (n : ℕ) :
      let t := (if b then (⟨m,-1⟩:R m) else h m)*
        ((if b then (u m)⁻¹ else u m)^n).val
      0<t.re ∧ (if b then t.im<0 else 0<t.im) := by
    induction n with
    | zero => cases b <;> simpa [h] using (show 0<m by omega)
    | succ n ih =>
      rw [pow_succ (if b then (u m)⁻¹ else u m) n,Units.val_mul,← mul_assoc]
      let t := (if b then (⟨m,-1⟩:R m) else h m)*
        ((if b then (u m)⁻¹ else u m)^n).val
      change 0<t.re ∧ _ at ih; obtain ⟨r,i⟩ := ih
      cases b <;> dsimp only [Bool.false_eq_true,ite_false,ite_true] at i ⊢
      · change 0<_*(m^2-1)+(m^2-2)*_*m ∧ 0<_*m+_*(m^2-1); constructor
        · exact add_pos (mul_pos r D) (mul_pos (mul_pos C i) (by omega : 0<m))
        · exact add_pos (mul_pos r (by omega : 0<m)) (mul_pos i D)
      · change 0<_*(m^2-1)+(m^2-2)*_*(-m) ∧ _*(-m)+_*(m^2-1)<0
        constructor <;> nlinarith [mul_pos r D,mul_pos (mul_pos C (neg_pos.mpr i)) (by omega : 0<m),
          mul_pos r (by omega : 0<m),mul_pos (neg_pos.mpr i) D]
  cases k with
  | ofNat n => have H := pow false n; change 0<_ ∧ (0<_ ↔ _); simpa using H
  | negSucc n =>
    have H := pow true n
    rw [zpow_negSucc,← inv_pow,pow_succ' ((u m)⁻¹) n,Units.val_mul,← mul_assoc,flip]
    refine ⟨H.1,?_⟩; have T : ((⟨m,-1⟩:R m)*((u m)⁻¹^n).val).im<0 := H.2
    omega

/-- **The norm-two solutions form one signed orbit for every radicand two below a square.**
For an integer $m\ge2$, put $d=m^2-2$, $h=m+\sqrt d$ and $u=m^2-1+m\sqrt d$. An element $z=x+y\sqrt
d$ of $\mathbb Z[\sqrt d]$, with integer coordinates $x,y$, has $x^2-dy^2=2$ exactly when $z=\pm
hu^k$ for a unique sign and a unique $k\in\mathbb Z$, even when $d$ is not squarefree. For
$v_k=x_k+y_k\sqrt d=hu^k$: $x_k>0$ for every $k$, and $y_k>0$ exactly when $k\ge0$; for all integers
$k$, $x_{k+1}=(m^2-1)x_k+dm\,y_k$ and $y_{k+1}=m\,x_k+(m^2-1)y_k$. Every pair of positive integers
$a,b$ with $a^2-db^2=1$ has $b\ge m$.

Source: K. Conrad, [*Pell’s equation, II*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn2.pdf),
Appendix A, Theorem A.1, pp. 12–13. The signed indexing and positive recurrence are derived. -/
public theorem the_single_norm_two_orbit_in_the_orders_of_radicand_m_squared_minus_two
    (m : ℤ) (M : 2 ≤ m) :
    let h : Zsqrtd (m^2-2) := ⟨m,1⟩
    let u : (Zsqrtd (m^2-2))ˣ := Units.mkOfMulEqOne ⟨m^2-1,m⟩ ⟨m^2-1,-m⟩ (by
      apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring)
    let v (k : ℤ) := h*(u^k).val
    (∀ z : Zsqrtd (m^2-2), z.norm=2 ↔ ∃! p : Bool × ℤ, (if p.1 then -v p.2 else v p.2)=z) ∧
    (∀ k, 0<(v k).re ∧ (0<(v k).im ↔ 0≤k)) ∧
    (∀ k, (v (k+1)).re=(m^2-1)*(v k).re+(m^2-2)*m*(v k).im ∧
      (v (k+1)).im=m*(v k).re+(m^2-1)*(v k).im) ∧
    (∀ a b : ℤ, 0<a → 0<b → a^2-(m^2-2)*b^2=1 → m≤b) := by
  have sg (p : Bool × ℤ) : (if p.1 then -(h m*(u m^p.2).val) else h m*(u m^p.2).val)=emit m p := by
    rcases p with ⟨b,k⟩; cases b <;> simp [emit,signed]
  let v (k : ℤ) := h m*(u m^k).val
  change (∀ z : R m, z.norm=2 ↔ ∃! p : Bool × ℤ, (if p.1 then -v p.2 else v p.2)=z) ∧ _
  have norm (k : ℤ) : (v k).norm=2 := by
    dsimp only [v]; rw [Zsqrtd.norm_mul,norms,mul_one]; change m*m-(m^2-2)*1*1=2; ring
  refine ⟨fun z ↦ ⟨fun N ↦ ?_,?_⟩,positive m M,?_,?_⟩
  · dsimp only [v]; simp only [sg]; exact (inj m M).existsUnique_of_mem_range (sur m M z N)
  · rintro ⟨⟨b,k⟩,rfl,_⟩; cases b <;> simp [norm,Zsqrtd.norm_neg]
  · intro k
    have E : v (k+1)=v k*(u m).val := by
      dsimp only [v]; rw [zpow_add,zpow_one,Units.val_mul,mul_assoc]
    change (v (k+1)).re=_ ∧ (v (k+1)).im=_; rw [E]
    constructor
    · change (v k).re*(m^2-1)+(m^2-2)*(v k).im*m=_;
      change _=(m^2-1)*(v k).re+(m^2-2)*m*(v k).im; ring
    · change (v k).re*m+(v k).im*(m^2-1)=m*(v k).re+(m^2-1)*(v k).im; ring
  · intro a b A B E; by_contra! H
    have pos : 0<m*b := mul_pos (by omega) B
    have lo : m*b-1<a := (sq_lt_sq₀ (by omega) A.le).mp
      (by nlinarith only [E,mul_pos B (sub_pos.mpr H)])
    have hi : a<m*b := (sq_lt_sq₀ A.le pos.le).mp (by nlinarith [sq_nonneg (b-1)])
    omega

end MetaMathlibExt
