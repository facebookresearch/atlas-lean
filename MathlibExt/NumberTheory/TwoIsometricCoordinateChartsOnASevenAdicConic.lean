/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-! # Two coordinates for a residue box on a seven-adic conic -/

namespace MetaMathlibExt
open PadicInt Polynomial
local instance chartConicSevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
private lemma small (x : ℤ_[7]) : ‖x‖<1 ↔ toZMod x=0 := by
  rw [norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,← maximalIdeal_eq_span_p,← ker_toZMod]; rfl
private lemma unitNorm (x : ℤ_[7]) (h : toZMod x ≠ 0) : ‖x‖=1 :=
  le_antisymm (norm_le_one _) (le_of_not_gt fun s ↦ h ((small x).mp s))
private lemma coord (x : ℤ_[7]) (r : ℕ) (h : (r : ZMod 7) ^ 2 + (toZMod x) ^ 2 + 4 = 0)
    (nz : (2 : ZMod 7) * r ≠ 0) : ∃! a : ℤ_[7], a^2+x^2+4=0 ∧ toZMod a=r := by
  let f : ℤ_[7][X] := X^2+C (x^2+4)
  have E (z : ℤ_[7]) : f.aeval z=z^2+x^2+4 := by simp [f,add_assoc]
  have N : ‖f.derivative.aeval (r:ℤ_[7])‖=1 := by
    have D : f.derivative=2*X := by
      rw [show f=X^2+C (x^2+4) from rfl,derivative_add,derivative_C]
      simp [one_add_one_eq_two,map_ofNat]
    apply unitNorm; simpa only [D,map_mul,map_ofNat,aeval_X,map_natCast] using nz
  have L : ‖f.aeval (r:ℤ_[7])‖<1 := (small _).mpr (by simpa [E,map_ofNat] using h)
  obtain ⟨z,Z,M,_,U⟩ := hensels_lemma (F:=f) (a:=(r:ℤ_[7])) (by
    rwa [N,one_pow])
  rw [N,small,map_sub,map_natCast,sub_eq_zero] at M
  refine ⟨z,⟨(E z).symm.trans Z,M⟩,?_⟩; rintro u ⟨A,B⟩; apply U
  · rwa [E]
  · rw [N,small,map_sub,map_natCast,B,sub_self]

/-- **Either coordinate gives an isometric chart on a seven-adic conic residue box.**
In the $7$-adic integers, the solutions of $x^2+y^2=-4$ with $x\in1+7\mathbb Z_7$ and
$y\in3+7\mathbb Z_7$ form the graph of a bijective isometry $e$ from $1+7\mathbb Z_7$ onto
$3+7\mathbb Z_7$: such a pair is a solution exactly when $y=e(x)$, and
$|e(x)-e(x')|_7=|x-x'|_7$. This graph is infinite. It contains the distinct points $(a,3)$ and
$(1,b)$, where $a\in1+7\mathbb Z_7$, $b\in3+7\mathbb Z_7$, $a^2=-13$, $b^2=-5$, $a\equiv141$
and $b\equiv311\pmod{343}$.

Source: K. Conrad, [*A multivariable Hensel’s lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/multivarhensel.pdf),
Example 2.2, p. 2. The full graph, its isometry and the residues mod 343 are derived here. -/
public theorem two_isometric_coordinate_charts_on_a_seven_adic_conic :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    let A := {x : ℤ_[7] // toZMod x=1}; let B := {y : ℤ_[7] // toZMod y=3}
    ∃ e : A ≃ B, (∀ (x : A) (y : B), x.val^2+y.val^2+4=0 ↔ e x=y) ∧
      (∀ x x' : A, ‖(e x).val-(e x').val‖=‖x.val-x'.val‖) ∧
      Infinite {z : A × B // z.1.val^2+z.2.val^2+4=0} ∧
      ∃ a b : ℤ_[7], toZMod a=1 ∧ toZMod b=3 ∧ a^2+13=0 ∧ b^2+5=0 ∧
        toZModPow 3 a=141 ∧ toZModPow 3 b=311 ∧ (a,(3:ℤ_[7]))≠(1,b) := by
  classical
  let A := {x : ℤ_[7] // toZMod x=1}; let B := {y : ℤ_[7] // toZMod y=3}
  let rel (x : A) (y : B) := x.val^2+y.val^2+4=0
  have xy (x : A) : ∃! y : B, rel x y := by
    obtain ⟨z,⟨Z,M⟩,U⟩ := coord x.val 3 (by rw [x.property]; decide) (by decide)
    exact ⟨⟨z,M⟩,by dsimp [rel]; linear_combination Z,fun v h ↦ Subtype.ext
      (U v.val ⟨by dsimp [rel] at h; linear_combination h,v.property⟩)⟩
  have yx (y : B) : ∃! x : A, rel x y := by
    obtain ⟨z,⟨Z,M⟩,U⟩ := coord y.val 1 (by rw [y.property]; decide) (by decide)
    exact ⟨⟨z,M⟩,Z,fun v h ↦ Subtype.ext (U v.val ⟨h,v.property⟩)⟩
  let e : A ≃ B := Equiv.ofBijective (fun x : A ↦ (xy x).exists.choose) (by
    constructor
    · intro x y H; dsimp only at H; have hx := (xy x).exists.choose_spec; rw [H] at hx
      exact (yx _).unique hx (xy y).exists.choose_spec
    · intro y; obtain ⟨x,X⟩ := (yx y).exists
      exact ⟨x,(xy x).unique (xy x).exists.choose_spec X⟩)
  have graph (x : A) : rel x (e x) := (xy x).exists.choose_spec
  refine ⟨e,fun x y ↦ ⟨fun h ↦ (xy x).unique (graph x) h,fun h ↦ h ▸ graph x⟩,?_,?_,?_⟩
  · intro x u; have hx := graph x; have hu := graph u; dsimp only [rel] at hx hu
    have eq : ((e x).val-(e u).val)*((e x).val+(e u).val) = -(x.val-u.val)*(x.val+u.val) := by
      linear_combination hx-hu
    have n := congrArg norm eq; simp only [norm_mul,norm_neg] at n
    rwa [unitNorm ((e x).val+(e u).val) (by rw [map_add,(e x).property,(e u).property]; decide),
      unitNorm (x.val+u.val) (by rw [map_add,x.property,u.property]; decide),mul_one,mul_one] at n
  · let g (n : ℕ) : A := ⟨1+7*n,by simp [map_ofNat,show (7:ZMod 7)=0 by decide]⟩
    apply Infinite.of_injective (fun n : ℕ ↦
      (⟨(g n,e (g n)),graph _⟩ : {z : A × B // z.1.val^2+z.2.val^2+4=0}))
    intro i j h; have eq := congrArg (fun z ↦ z.val.1.val) h
    change (1:ℤ_[7])+7*i=1+7*j at eq
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (7:ℤ_[7])≠0) (add_left_cancel eq))
  · let I : A := ⟨1,by simp⟩; let J : B := ⟨3,by simp [map_ofNat]⟩
    let a := (e.symm J).val; let b := (e I).val
    have ar := (e.symm J).property; have br := (e I).property
    have h := graph (e.symm J); rw [e.apply_symm_apply] at h; have j := graph I
    have ha : a^2+13=0 := by change a^2+3^2+4=0 at h; linear_combination h
    have hb : b^2+5=0 := by change 1^2+b^2+4=0 at j; linear_combination j
    have residue (z : ℤ_[7]) (r c t : ℕ) (Z : z^2+c=0) (R : toZMod z=r)
        (non : (r:ZMod 7)+t≠0) (rep : (t:ZMod 343)^2+c=0) : toZModPow 3 z=t := by
      have U := (PadicInt.isUnit_iff.mpr (unitNorm (z+t) (by rwa [map_add,map_natCast,R]))).map
        (toZModPow 3)
      simp only [map_add,map_natCast] at U
      have E := congrArg (toZModPow 3) Z; simp only [map_add,map_pow,map_natCast,map_zero] at E
      apply sub_eq_zero.mp; apply U.mul_left_inj.mp; rw [zero_mul]; linear_combination E-rep
    refine ⟨a,b,ar,br,ha,hb,residue a 1 13 141 ha ar (by decide) (by decide),
      residue b 3 5 311 hb br (by decide) (by decide),?_⟩
    intro E; have H := congrArg Prod.fst E; change a=1 at H; rw [H] at ha; norm_num at ha

end MetaMathlibExt
