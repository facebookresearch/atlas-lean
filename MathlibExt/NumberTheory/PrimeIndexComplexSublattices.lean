/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# Prime-index sublattices of a based complex lattice

## References

* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31, worked example, pp. 72–73.
-/

namespace PeriodPair

private def row (p : ℕ) (s : Option (ZMod p)) : ℤ × ℤ →+ ZMod p where
  toFun v := match s with
    | none => v.1
    | some j => v.2-j*v.1
  map_zero' := by cases s <;> simp
  map_add' := by rintro ⟨x,y⟩ ⟨z,w⟩; cases s <;> simp; ring

private lemma row_sur (p : ℕ) [Fact p.Prime] (s : Option (ZMod p)) :
    Function.Surjective (row p s) := by
  intro t; cases s with
  | none => exact ⟨(t.val,0),by change ((t.val:ℤ):ZMod p)=t; simp⟩
  | some j => exact ⟨(0,t.val),by change ((t.val:ℤ):ZMod p)-j*(0:ℤ)=t; simp⟩

private lemma row_inj (p : ℕ) [Fact p.Prime] : Function.Injective (fun s => (row p s).ker) := by
  intro s t h
  change (row p s).ker=(row p t).ker at h
  have eqn (x y : ℤ) : row p s (x,y)=0 ↔ row p t (x,y)=0 := by
    change (x,y) ∈ (row p s).ker ↔ (x,y) ∈ (row p t).ker; rw [h]
  cases s with
  | none => cases t with
    | none => rfl
    | some k => have H := (eqn 0 1).mp (by simp [row]); simp [row] at H
  | some j => cases t with
    | none => have H := (eqn 0 1).mpr (by simp [row]); simp [row] at H
    | some k =>
      have H := (eqn 1 j.val).mp (by simp [row]); apply congrArg some
      apply sub_eq_zero.mp; simpa [row] using H

private lemma classify {p : ℕ} [hp : Fact p.Prime] (A : AddSubgroup (ℤ × ℤ)) (hA : A.index = p) :
    ∃ s, (row p s).ker=A := by
  classical
  let G := (ℤ × ℤ) ⧸ A
  have card : Nat.card G=p := hA
  obtain ⟨iso⟩ : Nonempty (G ≃+ ZMod p) := by
    let e := zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card card)
    exact ⟨e.symm.trans (ZMod.ringEquivCongr card).toAddEquiv⟩
  let F := iso.toAddMonoidHom.comp (QuotientAddGroup.mk' A)
  have ker : F.ker=A := by
    ext v; change iso (QuotientAddGroup.mk v)=0 ↔ _
    rw [map_eq_zero_iff _ iso.injective]; exact QuotientAddGroup.eq_zero_iff v
  let a := F (1,0); let b := F (0,1)
  have ev (x y : ℤ) : F (x,y) = x*a+y*b := by
    have E : (x,y) = x • ((1,0):ℤ × ℤ) + y • (0,1) := by ext <;> simp
    conv_lhs => rw [E,map_add,map_zsmul,map_zsmul]; simp [a,b]
  rw [←ker]
  by_cases hb : b=0
  · have ha : a ≠ 0 := by
      intro ha; obtain ⟨v,hv⟩ := (iso.surjective.comp (QuotientAddGroup.mk'_surjective A)) 1
      obtain ⟨x,y⟩ := v; change F (x,y)=1 at hv; rw [ev,ha,hb] at hv; simp at hv
    refine ⟨none,?_⟩; ext ⟨x,y⟩; change (x:ZMod p)=0 ↔ F (x,y)=0; rw [ev,hb]; simp [ha]
  · refine ⟨some (-a/b),?_⟩; ext ⟨x,y⟩
    change (y:ZMod p)-(-a/b)*x=0 ↔ F (x,y)=0; rw [ev]; field_simp; ring_nf

/-- **The prime-index sublattices of a based complex lattice.**
For prime $p$, a lattice with period basis $\omega_1,\omega_2$ has exactly $p+1$
sublattices of index $p$. Those indexed by $j\in\mathbb F_p$ have the basis
$\omega_1+j\omega_2,p\omega_2$, using the least nonnegative lift of $j$. The remaining
one has basis $p\omega_1,\omega_2$. The equivalence and the membership formulas distinguish
these as actual subgroups of the given lattice.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), version 1.31, worked prime-index sublattice example, pp. 72–73. -/
public theorem prime_index_complex_sublattice_representatives (L : PeriodPair) (p : ℕ)
    [Fact p.Prime] :
    let S := {A : AddSubgroup L.lattice // A.index=p}
    Nat.card S = p+1 ∧ ∃ e : Option (ZMod p) ≃ S, ∀ z : L.lattice,
      (z ∈ (e none).val ↔ ∃ u v : ℤ, (z:ℂ)=(p*u:ℤ)*L.ω₁+(v:ℂ)*L.ω₂) ∧
      ∀ j, z ∈ (e (some j)).val ↔ ∃ u v : ℤ,
        (z:ℂ)=(u:ℂ)*(L.ω₁+(j.val:ℂ)*L.ω₂)+(v:ℂ)*((p:ℂ)*L.ω₂) := by
  intro S
  classical
  let B := L.latticeEquivProd.toAddEquiv
  let V (s : Option (ZMod p)) := (row p s).ker.comap B.toAddMonoidHom
  have idx (s) : (V s).index=p := by
    rw [AddSubgroup.index_comap_of_surjective _ B.surjective,AddSubgroup.index_ker,
      AddMonoidHom.range_eq_top.mpr (row_sur p s),Nat.card_congr AddSubgroup.topEquiv.toEquiv,
      Nat.card_zmod]
  let mapS (s) : S := ⟨V s,idx s⟩
  have inj : Function.Injective mapS := by
    intro i j e; apply row_inj p; ext x
    have eqn := congrArg Subtype.val e
    have H : B.symm x ∈ V i ↔ B.symm x ∈ V j := by rw [show V i=V j from eqn]
    simpa [V] using H
  have sur : Function.Surjective mapS := by
    rintro ⟨A,hA⟩
    obtain ⟨s,hs⟩ := classify (p := p) (A.map B.toAddMonoidHom)
      ((A.index_map_equiv B).trans hA)
    refine ⟨s,Subtype.ext ?_⟩; change (row p s).ker.comap B.toAddMonoidHom=A
    rw [hs,AddSubgroup.comap_map_eq_self_of_injective B.injective]
  let e := Equiv.ofBijective mapS ⟨inj,sur⟩
  refine ⟨by rw [←Nat.card_congr e,Finite.card_option,Nat.card_zmod],e,?_⟩
  intro z
  let x := (B z).1; let y := (B z).2
  have rep (a b : ℤ) : (z:ℂ)=a*L.ω₁+b*L.ω₂ ↔ x=a ∧ y=b := by
    rw [← L.latticeEquiv_symm_apply (a,b)]
    change (z:ℂ)=(B.symm (a,b):L.lattice).val ↔ _
    rw [Subtype.coe_inj,←B.apply_eq_iff_eq,B.apply_symm_apply,Prod.ext_iff]
  constructor
  · change (x:ZMod p)=0 ↔ _; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨u,hu⟩; exact ⟨u,y,(rep ..).mpr ⟨hu,rfl⟩⟩
    · rintro ⟨u,v,h⟩; exact ⟨u,((rep ..).mp h).1⟩
  · intro j; change (y:ZMod p)-j*x=0 ↔ _
    have jcast : ((j.val:ℤ):ZMod p)=j := by simp
    conv_lhs => rw [←jcast,←Int.cast_mul,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    have form (u v : ℤ) : (u:ℂ)*(L.ω₁+(j.val:ℂ)*L.ω₂)+(v:ℂ)*((p:ℂ)*L.ω₂) =
        (u:ℂ)*L.ω₁+((j.val*u+p*v:ℤ):ℂ)*L.ω₂ := by push_cast; ring
    constructor
    · rintro ⟨v,hv⟩; refine ⟨x,v,?_⟩; rw [form]; exact (rep ..).mpr ⟨rfl,by linarith⟩
    · rintro ⟨u,v,h⟩; rw [form] at h; obtain ⟨hu,hv⟩ := (rep ..).mp h
      exact ⟨v,by rw [hu,hv]; ring⟩

end PeriodPair
