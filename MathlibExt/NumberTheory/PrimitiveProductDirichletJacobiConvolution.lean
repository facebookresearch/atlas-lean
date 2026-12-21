/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic.LinearCombination

/-! # Jacobi convolution for a primitive product of Dirichlet characters -/

namespace MetaMathlibExt

/-- **Jacobi convolution of two Dirichlet characters with primitive product.**
Let $m\ge 1$ and let $\chi,\varphi$ be complex Dirichlet characters modulo $m$, extended by
zero on nonunits of $\mathbb Z/m\mathbb Z$. If their product $\chi\varphi$ has conductor $m$
(no primitivity is assumed of $\chi$ or $\varphi$ separately), then for every $r$ modulo $m$,
$$\sum_{a \bmod m}\chi(a)\,\varphi(r-a)=(\chi\varphi)(r)\,J(\chi,\varphi),\qquad
J(\chi,\varphi)=\sum_{a \bmod m}\chi(a)\,\varphi(1-a).$$
In particular the left-hand sum vanishes when $r$ is not a unit modulo $m$.

Source: K. Conrad, [*Gauss and Jacobi sums on finite fields and Z/mZ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf),
Theorem 4.22, p. 17, specialized to $\mathbb Z/m\mathbb Z$; cf. Theorem 3.15, pp. 8–9. -/
public theorem primitive_product_dirichlet_jacobi_convolution {m : ℕ} [NeZero m]
    (χ φ : DirichletCharacter ℂ m) (h : (χ * φ).IsPrimitive) (r : ZMod m) :
    ∑ a : ZMod m, χ a * φ (r - a) = (χ * φ) r * jacobiSum χ φ := by
  classical
  let S (t : ZMod m) := ∑ a : ZMod m, χ a * φ (t-a)
  have scale (u : (ZMod m)ˣ) (t : ZMod m) : S (u*t)=(χ*φ) u*S t := by
    change (∑ a, χ a*φ (↑u*t-a))=_
    rw [← Equiv.sum_comp u.mulLeft (fun a : ZMod m ↦ χ a*φ (↑u*t-a))]
    simp only [Units.mulLeft_apply,← mul_sub,map_mul,MulChar.mul_apply,S,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; ring
  by_cases unit : IsUnit r
  · obtain ⟨u,rfl⟩ := unit; simpa only [mul_one,S,jacobiSum] using scale u 1
  rw [MulChar.map_nonunit _ unit,zero_mul]; change S r=0
  by_contra ns
  let g := r.val.gcd m; let d := m/g
  have hg : g ∣ m := Nat.gcd_dvd_right ..
  have hr : g ∣ r.val := Nat.gcd_dvd_left ..
  have dg : d*g=m := Nat.div_mul_cancel hg
  have hd : d∣m := ⟨g,dg.symm⟩
  have kill : (d:ZMod m)*r=0 := by
    obtain ⟨v,V⟩ := hr
    rw [← ZMod.natCast_zmod_val r,V,Nat.cast_mul,← mul_assoc,← Nat.cast_mul,dg,ZMod.natCast_self,
      zero_mul]
  have g1 : 1<g := by
    have N : ¬r.val.Coprime m := by simpa only [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    have G : g≠0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ (NeZero.pos m))
    change g≠1 at N; omega
  have thru : (χ*φ).FactorsThrough d := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr
    intro u hu
    rw [MonoidHom.mem_ker,← Units.val_inj,Units.val_one,ZMod.unitsMap_def,Units.coe_map] at hu
    have he : ZMod.castHom hd (ZMod d) u.val=((u.val.val:ℤ):ZMod d) := by simp
    rw [MonoidHom.coe_ofClass,he,← Int.cast_one,eq_comm,ZMod.intCast_eq_intCast_iff_dvd_sub] at hu
    obtain ⟨k,K⟩ := hu
    have U : (u:ZMod m)-1= (d:ZMod m)*(k:ZMod m) := by
      have H := congrArg (fun z : ℤ ↦ (z:ZMod m)) K; push_cast at H; simpa using H
    have ur : (u:ZMod m)*r=r := by linear_combination r*U+(k:ZMod m)*kill
    have T := scale u r; rw [ur] at T
    have H : (χ*φ) u=1 := mul_right_cancel₀ ns (by simpa using T.symm : (χ*φ) u*S r=1*S r)
    exact Units.ext H
  have LT : d<m := Nat.div_lt_self (NeZero.pos m) g1
  have bound : (χ*φ).conductor≤d := Nat.sInf_le thru
  change (χ*φ).conductor=m at h; omega

end MetaMathlibExt
