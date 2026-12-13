/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.LocalRing.Pullback
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ThreeAdicSpectrum
public local instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev O := ℤ_[3]
private abbrev V := Fin 5 → O
/-- The five values of the operator at three, ordered by the two old and three new systems. -/
public noncomputable def atThree (s : ℤ_[3]) : Fin 5 → ℤ_[3] := ![-1+s,-1-s,-1,1,1]
/-- The values of the operator at nineteen. -/
public noncomputable def atNineteen : Fin 5 → ℤ_[3] := ![1,1,-1,-1,-1]
/-- The values of the operator at two. -/
public noncomputable def atTwo : Fin 5 → ℤ_[3] := ![0,0,-2,1,-2]
/-- The algebra generated over the three-adic integers by the three operators. -/
public noncomputable def generated (s : ℤ_[3]) : Subalgebra ℤ_[3] (Fin 5 → ℤ_[3]) :=
  Algebra.adjoin ℤ_[3] {atThree s,atNineteen,atTwo}
private noncomputable abbrev red := PadicInt.toZMod (p:=3)
private noncomputable def eval (i : Fin 5) : V →ₐ[O] O := Pi.evalAlgHom O (fun _ : Fin 5 => O) i
private def glue : Subalgebra O V where
  carrier := {z | red (z 3)=red (z 4)}
  add_mem' := fun h k => by
    simpa only [Set.mem_ofPred_eq,Pi.add_apply,map_add] using congrArg₂ (·+·) h k
  mul_mem' := fun h k => by
    simpa only [Set.mem_ofPred_eq,Pi.mul_apply,map_mul] using congrArg₂ (·*·) h k
  algebraMap_mem' _ := rfl
private lemma sqrt : ∃ s : O,s^2= -2 ∧ IsUnit s := by
  open Polynomial in
    let f : ℤ[X] := X^2+2
  have v : f.aeval (1:O)=3 := by norm_num [f,map_ofNat]
  have w : f.derivative.aeval (1:O)=2 := by norm_num [f,Polynomial.derivative_pow,map_ofNat]
  have n2 : ‖(2:O)‖=1 := PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 3 2)
  obtain ⟨s,h,_⟩ := hensels_lemma (F:=f) (a:=(1:O)) (by
    rw [v,w,n2,show ‖(3:O)‖=(3:ℝ)⁻¹ from PadicInt.norm_p]; norm_num)
  have e : s^2= -2 := by
    have d : s^2+2=0 := by simpa [f,map_ofNat] using h
    linear_combination d
  have hu : IsUnit (s*s) := by rw [←sq,e]; exact (PadicInt.isUnit_iff.mpr n2).neg
  exact ⟨s,e,isUnit_of_mul_isUnit_left hu⟩
private lemma redEq (x y : O) : red x=red y ↔ 3∣y-x := by
  rw [←sub_eq_zero,←map_sub]; change x-y∈RingHom.ker red ↔ _
  rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
  exact dvd_sub_comm
private noncomputable def e (i : Fin 5) : V := fun j => if i=j then 1 else 0
private lemma full (s : O) (unit : IsUnit s) : generated s=glue := by
  apply le_antisymm
  · apply Algebra.adjoin_le; rintro _ (rfl|rfl|h)
    · rfl
    · rfl
    · obtain rfl := Set.mem_singleton_iff.mp h
      change red 1=red (-2); rw [map_one,map_neg,map_ofNat]; decide
  · intro z hz
    let A := generated s
    have a : atThree s∈A := Algebra.subset_adjoin (by simp)
    have b : atNineteen∈A := Algebra.subset_adjoin (by simp)
    have c : atTwo∈A := Algebra.subset_adjoin (by simp)
    obtain ⟨half,hh⟩ := isUnit_iff_dvd_one.mp (PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 3 2)) : IsUnit (2:O))
    obtain ⟨si,hi⟩ := isUnit_iff_dvd_one.mp unit
    let old : V := ![1,1,0,0,0]; let bc : V := ![0,0,0,1,1]
    have ho : old∈A := by
      convert A.smul_mem (A.add_mem b A.one_mem) half using 1
      funext i; fin_cases i <;> dsimp [old,atNineteen] <;>
        first | (solve | ring) | linear_combination hh
    have hn : 1-old∈A := A.sub_mem A.one_mem ho
    have hbc : bc∈A := by
      convert A.smul_mem (A.mul_mem hn (A.add_mem a A.one_mem)) half using 1
      funext i; fin_cases i <;> dsimp [bc,old,atThree] <;>
        first | (solve | ring) | linear_combination hh
    have h0 : e 0∈A := by
      convert A.smul_mem (A.mul_mem ho (A.add_mem a (A.algebraMap_mem (1+s)))) (half*si) using 1
      funext i; fin_cases i <;> dsimp [e,old,atThree] <;> first
      | (solve | ring)
      | change (1:O)=(half*si)*(1*((-1+s)+(1+s))); linear_combination (s*si)*hh+hi
    have h1 : e 1∈A := by
      convert A.sub_mem ho h0 using 1
      funext i; fin_cases i <;> dsimp [e,old] <;> ring
    have h2 : e 2∈A := by
      convert A.sub_mem hn hbc using 1
      funext i; fin_cases i <;> dsimp [e,old,bc] <;> ring
    have h4 : (3:O) • e 4∈A := by
      convert A.sub_mem hbc (A.mul_mem hbc c) using 1
      funext i; fin_cases i <;> dsimp [e,bc,atTwo] <;> ring
    obtain ⟨q,hq⟩ := (redEq ..).mp hz
    have rep : z=z 0 • e 0+z 1 • e 1+z 2 • e 2+z 3 • bc+q • ((3:O) • e 4) := by
      funext i; fin_cases i <;> dsimp [e,bc] <;> first | (solve | ring) | linear_combination hq
    rw [rep]; exact A.add_mem (A.add_mem (A.add_mem (A.add_mem (A.smul_mem h0 _) (A.smul_mem h1 _))
      (A.smul_mem h2 _)) (A.smul_mem hbc _)) (A.smul_mem h4 _)

private noncomputable abbrev PairOrder := red.pullback red
private lemma localPair : IsLocalRing PairOrder := by
  have surj : Function.Surjective red := fun x => ⟨x.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  let redLocal : IsLocalHom red := IsLocalHom.of_surjective red surj
  exact RingHom.isLocalRing_pullback red red
private noncomputable def parts : glue ≃+* O × O × O × PairOrder where
  toFun z := (z.val 0,z.val 1,z.val 2,⟨(z.val 3,z.val 4),z.prop⟩)
  invFun w := ⟨![w.1,w.2.1,w.2.2.1,w.2.2.2.val.1,w.2.2.2.val.2],w.2.2.2.prop⟩
  left_inv z := Subtype.ext (by funext i; fin_cases i <;> rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
private noncomputable def defect : V →+ ZMod 3 where
  toFun x := red (x 4)-red (x 3)
  map_zero' := by simp
  map_add' _ _ := by simp; ring
private lemma index : glue.toSubring.toAddSubgroup.index=3 := by
  have eq : glue.toSubring.toAddSubgroup=defect.ker := by
    ext z; change red (z 3)=red (z 4) ↔ red (z 4)-red (z 3)=0; rw [sub_eq_zero,eq_comm]
  have surj : Function.Surjective defect := fun x => ⟨![0,0,0,0,x.val],by
    change red (x.val:O)-red 0=x; rw [map_natCast,map_zero,sub_zero,ZMod.natCast_zmod_val]⟩
  rw [eq]; change Nat.card (V ⧸ defect.ker)=3
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective defect surj).toEquiv,
    Nat.card_eq_fintype_card,ZMod.card]
/-- The normalized Hecke rules needed through the Sturm bound for 57B and 57C. -/
@[expose] public def initial (u : ℕ → ℤ) (b : Bool) : Prop :=
  u 1=1 ∧ u 2=(if b then -2 else 1) ∧ u 3=1 ∧ u 5=(if b then 1 else -2) ∧
  u 7=(if b then 3 else 0) ∧ u 11=(if b then -3 else 0) ∧ u 13=(if b then -6 else 6) ∧
  (∀ m n,m.Coprime n → u (m*n)=u m*u n) ∧
  (∀ n,u (2^(n+2))=u 2*u (2^(n+1))-2*u (2^n)) ∧ u 9=u 3*u 3
private lemma window (u : ℕ → ℤ) (b : Bool) (h : initial u b) :
    ∀ n : Fin 13,(u (n.val+1):ZMod 3)=(![1,1,1,2,1,1,0,0,1,1,0,2,0] : Fin 13 → ZMod 3) n := by
  rcases h with ⟨h1,h2,h3,h5,h7,h11,h13,hm,ht,h9⟩
  have h4 : u 4=u 2*u 2-2*u 1 := ht 0
  have h8 : u 8=u 2*u 4-2*u 2 := ht 1
  have h6 : u 6=u 2*u 3 := hm 2 3 (by decide)
  have h10 : u 10=u 2*u 5 := hm 2 5 (by decide)
  have h12 : u 12=u 3*u 4 := hm 3 4 (by decide)
  intro n; cases b <;> fin_cases n <;>
    norm_num [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13] <;> decide
private lemma allCoeffs (u v : ℕ → ℤ) (hu : initial u false) (hv : initial v true)
    (sturm : (∀ n : Fin (2*(3+1)*(19+1)/12),(u (n.val+1):ZMod 3)=v (n.val+1)) →
      ∀ n,0<n → (u n:ZMod 3)=v n) : ∀ n,0<n → (u n:ZMod 3)=v n :=
  sturm fun i => (window _ _ hu i).trans (window _ _ hv i).symm
end ThreeAdicSpectrum
open ThreeAdicSpectrum
attribute [local instance] ThreeAdicSpectrum.primeThree

/-- **The five eigencharacters and four local factors of the level-fifty-seven Hecke ring.**
At level 57 take the old eigensystems from 19A and the newforms 57A, 57B, 57C as the five
rational 3-adic eigencharacters. The old polynomial is X²+2X+3, with roots −1±s, s²=−2.
In these coordinates U₃=(−1+s,−1−s,−1,1,1), U₁₉=(1,1,−1,−1,−1), T₂=(0,0,−2,1,−2).
They generate exactly {(x,y,z,b,c)∈ℤ₃⁵ : b≡c mod 3}, of index 3. Its local factors are
three copies of ℤ₃ and the single local ring {(b,c)∈ℤ₃² : b≡c mod 3}.
For the identification with the full Hecke algebra, assume the old/new eigenbasis and the
stated finite eigenvalues from the modular-form computation, the normalized Hecke coefficient
recurrences and the weight-two Sturm criterion at level 57. The subgroup index is 80;
the coefficients of 57B and 57C agree modulo 3 through 13 and hence at every positive index.
The congruence bounds the whole order from above; the three operators give the reverse inclusion.

Source: H. Darmon, F. Diamond and R. Taylor, *Fermat’s Last Theorem*,
[Example 1.43, pp. 43–44](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf#page=43). -/
public theorem the_five_eigencharacters_and_four_local_factors_of_the_level_fifty_seven_hecke_ring :
    (∃ s : ℤ_[3], s^2= -2 ∧ IsUnit s ∧ IsUnit ((-1+s)-(-1-s)) ∧
      (∀ x : ℤ_[3], x^2+2*x+3=(x-(-1+s))*(x-(-1-s))) ∧
      (∀ z, z∈generated s ↔ 3∣z 4-z 3) ∧ (generated s).toSubring.toAddSubgroup.index=3 ∧
      (∀ T : Subalgebra ℤ_[3] (Fin 5 → ℤ_[3]), atThree s∈T → atNineteen∈T → atTwo∈T →
        (∀ z∈T, 3∣z 4-z 3) → T=generated s) ∧
      Nonempty ((generated s) ≃+* ℤ_[3] × ℤ_[3] × ℤ_[3] ×
        (PadicInt.toZMod (p:=3)).pullback (PadicInt.toZMod (p:=3)))) ∧
    IsLocalRing ((PadicInt.toZMod (p:=3)).pullback (PadicInt.toZMod (p:=3))) ∧
    ∀ (u v : ℕ → ℤ), initial u false → initial v true →
      ((∀ n : Fin (2*(3+1)*(19+1)/12),(u (n.val+1):ZMod 3)=v (n.val+1)) →
        ∀ n,0<n → (u n:ZMod 3)=v n) → ∀ n,0<n → (u n:ZMod 3)=v n := by
  obtain ⟨s,hs,hu⟩ := sqrt
  refine ⟨⟨s,hs,hu,?_,fun x => ?_,fun z => ?_,?_,?_,?_⟩,localPair,allCoeffs⟩
  · rw [show -1+s-(-1-s)=2*s by ring]; apply IsUnit.mul _ hu
    exact PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 3 2))
  · linear_combination hs
  · rw [full s hu]; exact redEq _ _
  · rw [full s hu]; exact index
  · intro T a b c up; apply le_antisymm
    · rw [full s hu]; exact fun z hz => (redEq ..).mpr (up z hz)
    · apply Algebra.adjoin_le; rintro _ (rfl|rfl|h)
      · exact a
      · exact b
      · obtain rfl := Set.mem_singleton_iff.mp h; exact c
  · rw [full s hu]; exact ⟨parts⟩

end MetaMathlibExt
