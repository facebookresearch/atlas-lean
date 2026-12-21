/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace InformationTheory

private noncomputable def warmRead (x s n a b : ℝ) (k : ℕ) :=
  a+b*(s*x)^k*((n+k)*(1-x)+x)

private theorem warm_recover {x y s t n m a b c d : ℝ} (bx : 0 < b) (dy : 0 < d)
    (px : 0 < x) (py : 0 < y) (ux : x < 1) (uy : y < 1)
    (ps : 0 < s) (pt : 0 < t) (us : s ≤ 1) (ut : t ≤ 1)
    (eqn : ∀ k ≤ 4, warmRead x s n a b k = warmRead y t m c d k) :
    s*x=t*y ∧ n+x/(1-x)=m+y/(1-y) := by
  let R := s*x; let S := t*y; let A := b*((1-x)*n+x); let B := b*(1-x)
  let C := d*((1-y)*m+y); let D := d*(1-y)
  have bp : 0<B := mul_pos bx (sub_pos.mpr ux)
  have dp : 0<D := mul_pos dy (sub_pos.mpr uy)
  have rp : 0<R := mul_pos ps px; have sp : 0<S := mul_pos pt py
  have ru : R<1 := (mul_le_mul_of_nonneg_right us px.le).trans_lt (by simpa using ux)
  have su : S<1 := (mul_le_mul_of_nonneg_right ut py.le).trans_lt (by simpa using uy)
  let U := (R-1)*A+R*B; let V := (R-1)*B
  let W := (S-1)*C+S*D; let Z := (S-1)*D
  have curve (k : ℕ) (hk : k ≤ 4) : a+R^k*(A+k*B)=c+S^k*(C+k*D) := by
    dsimp [A,B,C,D,R,S]; have e := eqn k hk; unfold warmRead at e; linear_combination e
  have diff (k : ℕ) (hk : k<4) : R^k*(U+k*V)=S^k*(W+k*Z) := by
    dsimp [U,V,W,Z]; have f := curve (k+1) (by omega); rw [pow_succ,pow_succ,Nat.cast_add,
      Nat.cast_one] at f; linear_combination f - curve k (by omega)
  have e0 := diff 0 (by decide); have e1 := diff 1 (by decide)
  have e2 := diff 2 (by decide); have e3 := diff 3 (by decide)
  norm_num at e0 e1 e2 e3
  have jet (p u v : ℝ) (k : ℕ) :
      (p^k*(u+k*v))*(p^(k+2)*(u+(k+2)*v))-(p^(k+1)*(u+(k+1)*v))^2 =
      -(p^(2*k+2)*v^2) := by rw [show 2*k+2=k+k+2 by omega]; simp only [pow_add]; ring
  have j0 := jet R U V 0; have l0 := jet S W Z 0
  have j1 := jet R U V 1; have l1 := jet S W Z 1
  norm_num at j0 l0 j1 l1
  have k0 : R^2*V^2=S^2*Z^2 := by rw [e1,e2,e0] at j0; linarith only [j0,l0]
  have k1 : R^4*V^2=S^4*Z^2 := by rw [e1,e2,e3] at j1; linarith only [j1,l1]
  have vv : V≠0 := mul_ne_zero (sub_ne_zero.mpr ru.ne) bp.ne'
  have z : ((R-S)*(R+S))*(R^2*V^2)=0 := by linear_combination k1-S^2*k0
  have rs : R=S := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right
    (mul_ne_zero (pow_ne_zero _ rp.ne') (pow_ne_zero _ vv)))).resolve_right (add_pos rp sp).ne')
  have vZ : V=Z := by
    rw [← rs,← e0] at e1
    have e := mul_left_cancel₀ rp.ne' e1; linarith
  have BD : B=D := by
    dsimp [V,Z] at vZ; rw [← rs] at vZ
    exact mul_left_cancel₀ (sub_ne_zero.mpr ru.ne) vZ
  have AC : A=C := by
    dsimp [U,W] at e0; rw [← rs,← BD] at e0
    exact mul_left_cancel₀ (sub_ne_zero.mpr ru.ne) (add_right_cancel e0)
  have rat : A/B=C/D := by rw [AC,BD]
  have iden (x n b : ℝ) (nz : b≠0) (hx : x≠1) :
      b*((1-x)*n+x)/(b*(1-x))=n+x/(1-x) := by field_simp [nz,sub_ne_zero.mpr hx.symm]
  dsimp [A,B,C,D] at rat; rw [iden x n b bx.ne' ux.ne,iden y m d dy.ne' uy.ne] at rat
  exact ⟨rs,rat⟩

/-- **Two range gates identify an uncounted warm-up batch despite missed draws.**
For a threshold $h$, a retention $s$, a size $N\ge2$, an offset $a$ and a gain $b>0$, put
$\mathrm{read}_k=a+b\,s^k\bigl((N+k)h^{N+k-1}-(N+k-1)h^{N+k}\bigr)$. Take
$x,y\in(0,1)$, $s,t\in(0,1]$ and sizes $n,m\ge2$. If the five readings $k=0,\dots,4$ at
$(x,s,n)$ equal those at $(y,t,m)$ for some offsets and positive gains, then $sx=ty$ and
$n+x/(1-x)=m+y/(1-y)$. Such matches at both $(x,y)$ and $(x/2,y/2)$, each with its own offsets
and gains, hold exactly when $n=m$, $x=y$ and $s=t$. The readings at $(1/2,1,3)$ and
$(2/3,3/4,2)$ agree for every $k$ for suitable positive gains, so one threshold can hide
distinct sizes.

Reading, not proved here: $(N+k)h^{N+k-1}-(N+k-1)h^{N+k}$ is read as the probability that
$N+k$ independent uniform observations have range at most the fraction $h$ of the support width,
and $s^k$ as the probability that a detector retains the batch at each of $k$ independent
additions.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.18, p. 178, for independent uniform draws at an unknown scale.
Proved here: recovery using sample ranges, two thresholds and uncounted warm-up draws.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hidden_warmup_range_gates {x y s t : ℝ} {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (px : 0 < x) (ux : x < 1) (py : 0 < y) (uy : y < 1) (ps : 0 < s) (us : s ≤ 1)
    (pt : 0 < t) (ut : t ≤ 1) :
    let read := fun (h p : ℝ) (N : ℕ) (a b : ℝ) (k : ℕ) =>
      a+b*p^k*((N+k:ℝ)*h^(N+k-1)-(N+k-1:ℝ)*h^(N+k))
    let fits := fun h j => ∃ a b c d : ℝ, 0<b ∧ 0<d ∧ ∀ k≤4, read h s n a b k=read j t m c d k
    (fits x y → s*x=t*y ∧ (n:ℝ)+x/(1-x)=m+y/(1-y)) ∧
      ((fits x y ∧ fits (x/2) (y/2)) ↔ n=m ∧ x=y ∧ s=t) ∧
      ∃ b d : ℝ, 0<b ∧ 0<d ∧ ∀ k, read (1/2) 1 3 0 b k=read (2/3) (3/4) 2 0 d k := by
  dsimp only
  let read := fun (h p : ℝ) (N : ℕ) (a b : ℝ) (k : ℕ) =>
    a+b*p^k*((N+k:ℝ)*h^(N+k-1)-(N+k-1:ℝ)*h^(N+k))
  have norm (h p : ℝ) (N : ℕ) (hN : 1≤N) (a b : ℝ) (k : ℕ) :
      read h p N a b k=warmRead h p N a (b*h^(N-1)) k := by
    have e : N+k-1=N-1+k := by omega
    have e' : N+k=(N-1+k)+1 := by omega
    dsimp [read,warmRead]; rw [show h^(N+k)=h^((N-1+k)+1) by rw [← e'],e,pow_succ,pow_add,
      mul_pow]; ring
  have recover (h j : ℝ) (hp : 0<h) (hu : h<1) (jp : 0<j) (ju : j<1)
      (f : ∃ a b c d : ℝ, 0<b ∧ 0<d ∧ ∀ k≤4, read h s n a b k=read j t m c d k) :
      s*h=t*j ∧ (n:ℝ)+h/(1-h)=m+j/(1-j) := by
    obtain ⟨a,b,c,d,p,q,e⟩ := f
    exact warm_recover (mul_pos p (pow_pos hp _)) (mul_pos q (pow_pos jp _)) hp jp hu ju
      ps pt us ut fun k hk => by rw [← norm _ _ _ (by omega),← norm _ _ _ (by omega)]; exact e k hk
  refine ⟨recover x y px ux py uy,⟨?_,?_⟩,?_⟩
  · rintro ⟨f,g⟩; obtain ⟨rs,sh⟩ := recover x y px ux py uy f
    have half := (recover (x/2) (y/2) (by positivity) (by linarith) (by positivity)
      (by linarith) g).2
    have eq : x/((1-x)*(2-x))=y/((1-y)*(2-y)) := by
      have iden (v : ℝ) (u : v<1) : v/(1-v)-v/2/(1-v/2)=v/((1-v)*(2-v)) := by
        field_simp [show 1-v≠0 by linarith,show 2-v≠0 by linarith]; ring
      rw [← iden x ux,← iden y uy]; linarith
    have xy : x=y := by
      have e := (div_eq_div_iff (mul_pos (sub_pos.mpr ux) (by linarith : 0<2-x)).ne'
        (mul_pos (sub_pos.mpr uy) (by linarith : 0<2-y)).ne').mp eq
      have v : (x-y)*(2-x*y)=0 := by linear_combination e
      exact sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_right
        (by nlinarith [mul_pos px (sub_pos.mpr uy)]))
    rw [xy] at sh rs
    exact ⟨by exact_mod_cast (add_right_cancel sh),xy,mul_right_cancel₀ py.ne' rs⟩
  · rintro ⟨rfl,rfl,rfl⟩; constructor <;> exact ⟨0,1,0,1,by norm_num,by norm_num,fun _ _ => rfl⟩
  · refine ⟨16,9,by norm_num,by norm_num,fun k => ?_⟩
    change read _ _ _ _ _ _=read _ _ _ _ _ _
    rw [norm _ _ _ (by decide),norm _ _ _ (by decide)]; unfold warmRead; norm_num; ring

end InformationTheory
