/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Sqrt
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace MetaMathlibExt
namespace TrinomialCubes
public abbrev V := ℤ×ℤ×ℤ
public def N (x y z : ℤ) := (z-y-x)^3-27*x*y*z
public def signs : Finset ℤ := {1,-1,8,-8,27,-27,64,-64,125,-125}
public def solutions : Finset V := {(14,84,313),(28,168,626),(9,56,206),(42,252,939),(5,13,67),
  (1,1,7),(1,256,397),(3,307,549),(61,133,739)}
public abbrev valid (v : V) := 1≤v.1 ∧ v.1≤v.2.1 ∧ v.2.1≤1000 ∧ 1≤v.2.2 ∧ v.2.2≤1000 ∧
  N v.1 v.2.1 v.2.2∈signs
private def point (s k x : ℤ) : V :=
  let p:=(s^3-k)/(27*x); let d:=((x+s)^2+4*p).sqrt
  (x,(d-(x+s))/2,(d+(x+s))/2)
private lemma recover (x y z : ℤ) (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    point (z-y-x) (N x y z) x=(x,y,z) := by
  unfold point N; dsimp only
  have e : ((z-y-x)^3-((z-y-x)^3-27*x*y*z))/(27*x)=y*z := by
    rw [show (z-y-x)^3-((z-y-x)^3-27*x*y*z)=y*z*(27*x) by ring]
    exact Int.mul_ediv_cancel _ (by positivity)
  rw [e,show (x+(z-y-x))^2+4*(y*z)=(z+y)*(z+y) by ring,Int.sqrt_eq,Int.natCast_natAbs,
    abs_of_nonneg (by omega)]
  exact Prod.ext rfl (Prod.ext (by dsimp; omega) (by dsimp; omega))
private abbrev test (s k : ℤ) := (s ^ 3 - k) % 27 = 0 → ∀ j : Fin 125,
  let x:ℤ:=j.val+1
  (s^3-k)%(27*x)=0 → let v:=point s k x
  valid v → N v.1 v.2.1 v.2.2=k → v∈solutions
private lemma block0 : ∀ i : Fin 101,∀ j : Fin 10,test (10*i.val+j.val-5:ℤ) (1) := by decide +kernel
private lemma block1 : ∀ i : Fin 101,∀ j : Fin 10,test (10*i.val+j.val-5:ℤ) (-1) := by
  decide +kernel
private lemma block2 : ∀ i : Fin 101,∀ j : Fin 10,test (10*i.val+j.val-5:ℤ) (8) := by decide +kernel
private lemma block3 : ∀ i : Fin 101,∀ j : Fin 10,test (10*i.val+j.val-5:ℤ) (-8) := by
  decide +kernel
private lemma block4 : ∀ i : Fin 101,∀ j : Fin 10,test (10*i.val+j.val-5:ℤ) (27) := by
  decide +kernel
private lemma block5 : ∀ i : Fin 101,∀ j : Fin 10,test (10*i.val+j.val-5:ℤ) (-27) := by
  decide +kernel
private lemma block6 : ∀ i : Fin 101,∀ j : Fin 10,test (10*i.val+j.val-5:ℤ) (64) := by
  decide +kernel
private lemma block7 : ∀ i : Fin 101,∀ j : Fin 10,test (10*i.val+j.val-5:ℤ) (-64) := by
  decide +kernel
private lemma block8 : ∀ i : Fin 101,∀ j : Fin 10,test (10*i.val+j.val-5:ℤ) (125) := by
  decide +kernel
private lemma block9 : ∀ i : Fin 101,∀ j : Fin 10,test (10*i.val+j.val-5:ℤ) (-125) := by
  decide +kernel
private lemma grid (i : Fin 101) (j : Fin 10) (k : ℤ) (h : k ∈ signs) : test
    (10*i.val+j.val-5:ℤ) k := by
  simp only [signs,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h|h|h|h|h|h|h|h|h|h <;> subst k
  · exact block0 i j
  · exact block1 i j
  · exact block2 i j
  · exact block3 i j
  · exact block4 i j
  · exact block5 i j
  · exact block6 i j
  · exact block7 i j
  · exact block8 i j
  · exact block9 i j
private lemma bound (v : V) : v∈solutions ↔ valid v := by
  constructor
  · exact (by decide +kernel : ∀ v∈solutions,valid v) v
  · rintro h; obtain ⟨x,y,z⟩ := v; obtain ⟨hx,hxy,hy,hz,hzu,hk⟩ := h
    dsimp only at hx hxy hy hz hzu hk
    let s:=z-y-x; let k:=N x y z
    have e : s^3-k=x*y*(27*z) := by dsimp [s,k,N]; ring
    have low := (by decide +kernel : ∀ k∈signs,(-125:ℤ)≤k) k hk
    have lo : -5≤s := by
      by_contra! f; have q : s^3<(-5:ℤ)^3 := (Odd.strictMono_pow (by decide : Odd 3)) f
      nlinarith only [q,low,e,mul_nonneg (mul_nonneg (by omega : 0≤x) (by omega : 0≤y))
        (by omega : 0≤27*z)]
    have up : s≤998 := by dsimp [s]; omega
    let i : Fin 101 := ⟨(s+5).toNat/10,by omega⟩; let j : Fin 10 := ⟨(s+5).toNat%10,by omega⟩
    have id : 10*(i.val:ℤ)+j.val-5=s := by dsimp [i,j]; omega
    have t := grid i j k hk; rw [id] at t
    have mono : (z-y-x)^3≤(z-2*x)^3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone (by omega)
    have normLe : k≤(z-8*x)*(z+x)^2 := by
      dsimp [k,N]
      nlinarith only [mono,mul_nonneg (show 0≤27*x*z by positivity) (sub_nonneg.mpr hxy)]
    have xu : x≤125 := by
      by_contra! hh; have a : z-8*x≤ -8 := by omega
      have b : 126≤(z+x)^2 := by nlinarith [sq_nonneg (z+x-1)]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show z-8*x+8≤0 by omega) (sq_nonneg
        (z+x)),b,low,normLe]
    have x0 : ((x-1).toNat:ℤ)+1=x := by omega
    have t0 := t (by rw [e]; exact Int.emod_eq_zero_of_dvd ⟨x*y*z,by ring⟩) ⟨(x-1).toNat,by omega⟩
    dsimp only at t0; rw [x0] at t0
    have hh := t0 (by rw [e]; exact Int.emod_eq_zero_of_dvd ⟨y*z,by ring⟩)
    rw [show point s k x=(x,y,z) from recover x y z hx (by omega) (by omega)] at hh
    exact hh ⟨hx,hxy,hy,hz,hzu,hk⟩ rfl
public def fiber (k : ℤ) := solutions.filter fun v => N v.1 v.2.1 v.2.2=k
end TrinomialCubes
open TrinomialCubes

/-- **Ten cube fibers of the trinomial norm form at height one thousand.**
For N(x,y,z)=(z−y−x)³−27xyz let 1≤x≤y≤1000 and 1≤z≤1000. Of the ten fibers N=±j³,
1≤j≤5, exactly five are nonempty. At −1 and −8 the respective solutions are (14,84,313)
and (28,168,626). At −27 they are (9,56,206),(42,252,939); at +64 there is (5,13,67).
At −64 they are (1,1,7),(1,256,397),(3,307,549),(61,133,739). These nine triples
exhaust the stated range. With s=z−x−y one has 27xyz=s³−N and (y+z)²=(x+s)²+4yz.
Here −5≤s≤998. Since y≥x, one also has N≤(z−8x)(z+x)², which forces x≤125.

Source: Noam D. Elkies, *Rational points near curves and small nonzero |x³−y²| via lattice
reduction*, [§3.3, equations (23)–(25), pp. 19–21](https://arxiv.org/pdf/math/0005139#page=19).
The ten bounded fibers use the signed form N. -/
public theorem ten_cube_fibers_of_the_trinomial_norm_form_at_height_one_thousand :
    (∀ v,v∈solutions ↔ valid v) ∧ solutions.card=9 ∧ signs.card=10 ∧
    signs.filter (fun k => (fiber k).Nonempty)={-1,-8,-27,64,-64} ∧
    fiber (-1)={(14,84,313)} ∧ fiber (-8)={(28,168,626)} ∧
    fiber (-27)={(9,56,206),(42,252,939)} ∧ fiber 64={(5,13,67)} ∧
    fiber (-64)={(1,1,7),(1,256,397),(3,307,549),(61,133,739)} := ⟨bound,by decide +kernel⟩
end MetaMathlibExt
