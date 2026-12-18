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
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.Tactic

/-!
# Fiber multiplicity in a two-step Hecke lattice correspondence

## References

* J. S. Milne, *Modular Functions and Modular Forms*, v1.31, Example 5.32.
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

private lemma over_lattice {G : Type*} [AddCommGroup G] (A : AddSubgroup G) (p r : ℕ)
    [hp : Fact p.Prime] (hA : A.index = p ^ (r + 1)) : ∃ B : AddSubgroup G, A≤B ∧ B.index=p := by
  let F := G ⧸ A
  have hc : Nat.card (Multiplicative F)=p^(r+1) := hA
  let : Finite (Multiplicative F) := Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero _ hp.out.ne_zero)
  obtain ⟨K,hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := Multiplicative F) p
    (show p^r ∣ Nat.card (Multiplicative F) by rw [hc,pow_succ]; exact dvd_mul_right _ _)
  have hi := K.index_mul_card; rw [hK,hc,pow_succ'] at hi
  have eqn : K.index=p := Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) hi
  let H : AddSubgroup F := K.toAddSubgroup
  let q := QuotientAddGroup.mk' A
  refine ⟨H.comap q,?_,(H.index_comap_of_surjective (QuotientAddGroup.mk'_surjective A)).trans eqn⟩
  intro x hx; change QuotientAddGroup.mk x ∈ H; rw [(QuotientAddGroup.eq_zero_iff x).mpr hx]
  exact H.zero_mem

/-- **The intermediate-lattice multiplicity in a two-step Hecke correspondence.**
Fix a complex lattice $L$ and a sublattice $A$ of index $p^{r+1}$ for $p$ prime and
$r\ge1$. The number of index-$p$ sublattices of $L$ containing $A$ is $p+1$ when
$A\subseteq pL$, and one otherwise. This counts the chains $L\supseteq B\supseteq A$ with
$[L:B]=p$. The proof does not use $r\ge1$; the hypothesis is kept because the source states
the result only for $r\ge1$.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, §5, Example 5.32, pp. 82–83 (the prime-power multiplication rule), with the two cases in the lattice count on p. 71. -/
public theorem hecke_two_step_lattice_multiplicity (L : PeriodPair) (p r : ℕ) [Fact p.Prime]
    (_hr : 1 ≤ r) (A : AddSubgroup L.lattice) (hA : A.index = p ^ (r + 1)) :
    let P := (nsmulAddMonoidHom (α := L.lattice) p).range
    let targets := {B : AddSubgroup L.lattice // B.index=p ∧ A ≤ B}
    (A ≤ P → Nat.card targets=p+1) ∧ (¬A ≤ P → Nat.card targets=1) := by
  classical
  intro P targets
  let S := {B : AddSubgroup L.lattice // B.index=p}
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
  constructor
  · intro h
    let f : targets ≃ S := {
      toFun := fun t => ⟨t.val,t.2.1⟩
      invFun := fun t => ⟨t.val,t.2,h.trans (by
        rintro y ⟨w,rfl⟩; change p • w ∈ t.val; simpa only [t.2] using t.val.nsmul_index_mem w)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Nat.card_congr f,←Nat.card_congr e,Finite.card_option,Nat.card_zmod]
  · intro notle
    obtain ⟨w,hw,out⟩ := Set.not_subset.mp notle
    let q := B w
    have nonzero : ¬ ((q.1:ZMod p)=0 ∧ (q.2:ZMod p)=0) := by
      rintro ⟨h1,h2⟩; apply out
      obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
      obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
      refine ⟨B.symm (a,b),B.injective ?_⟩
      change B (p • B.symm (a,b))=q
      rw [map_nsmul,B.apply_symm_apply]
      exact Prod.ext (by simpa using ha.symm) (by simpa using hb.symm)
    have eqRow (s t : Option (ZMod p)) (hs : row p s q=0) (ht : row p t q=0) : s=t := by
      cases s with
      | none => cases t with
        | none => rfl
        | some k => change (q.1:ZMod p)=0 at hs
                    exact False.elim (nonzero ⟨hs,by simpa [row,hs] using ht⟩)
      | some j => cases t with
        | none => change (q.1:ZMod p)=0 at ht
                  exact False.elim (nonzero ⟨ht,by simpa [row,ht] using hs⟩)
        | some k =>
          apply congrArg some
          have x : (q.1:ZMod p)≠0 := fun h => nonzero ⟨h,by simpa [row,h] using hs⟩
          apply mul_right_cancel₀ x
          exact (sub_eq_zero.mp hs).symm.trans (sub_eq_zero.mp ht)
    have ss : Subsingleton targets := ⟨by
      intro T₁ T₂
      obtain ⟨s,es⟩ := sur ⟨T₁.val,T₁.2.1⟩; obtain ⟨t,et⟩ := sur ⟨T₂.val,T₂.2.1⟩
      have e1 : V s=T₁.val := congrArg Subtype.val es
      have e2 : V t=T₂.val := congrArg Subtype.val et
      have a1 : w ∈ V s := e1 ▸ T₁.2.2 hw; have a2 : w ∈ V t := e2 ▸ T₂.2.2 hw
      exact Subtype.ext (e1.symm.trans ((congrArg V (eqRow s t a1 a2)).trans e2))⟩
    obtain ⟨T,hT,hp⟩ := over_lattice A p r hA
    exact Nat.card_of_subsingleton (⟨T,hp,hT⟩ : targets)

end PeriodPair
