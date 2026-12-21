/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.NormalBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic

/-!
# Subgroup sums of a normal basis

## References

* Keith Conrad, *Linear independence of characters*, Theorem 3.8.
-/

open Module
open scoped IntermediateField
namespace IntermediateField

open Classical in
/-- **Subgroup traces of a normal element generate the corresponding fixed fields.**
Let $L/K$ be a finite Galois extension with Galois group $G$, and let $a \in L$ be a normal
element: the conjugates $g(a)$, $g \in G$, form a basis of $L$ over $K$. Let $H$ be any
subgroup of $G$ and let $x = \sum_{h \in H} h(a)$. Then an element $g \in G$ fixes $x$ if and only
if $g \in H$, and $K(x)$ equals the fixed field of $H$. If moreover $H$ is normal, the fixed
field of $H$ has a basis over $K$ indexed by the cosets $G/H$ whose vector at the coset of $g$
is $g(x)$. The theorem is stated for the sum $\sum_{h \in H} h(a)$ itself, not in terms of
`Algebra.trace`.

Source: Keith Conrad, [*Linear independence of characters*](https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf), Theorem 3.8, p. 5. -/
public theorem normal_basis_subgroup_trace_fixed_field {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (a : L) (b : Basis (L ≃ₐ[K] L) K L) (hb : ∀ g, b g = g a) (H : Subgroup (L ≃ₐ[K] L)) :
    let x := ∑ h : H, h.val a
    (∀ g : L ≃ₐ[K] L, g x=x ↔ g ∈ H) ∧ K⟮x⟯=fixedField H ∧
      (H.Normal → ∃ B : Basis ((L ≃ₐ[K] L) ⧸ H) K (fixedField H),
        ∀ g : L ≃ₐ[K] L, (B (QuotientGroup.mk g) : L)=g x) := by
  classical
  intro x; let G := L ≃ₐ[K] L
  let q (g : G) : G ⧸ H := QuotientGroup.mk g
  have eqcos (g s : G) : q g=q s ↔ g⁻¹*s ∈ H := QuotientGroup.eq
  have rep (g s : G) : b.repr (g x) s = if q g=q s then 1 else 0 := by
    have E : g x = ∑ h : H, b (g*h.val) := by simp only [x,map_sum,hb]; rfl
    rw [E,map_sum,Finset.sum_apply']; simp only [Basis.repr_self_apply]
    by_cases e : q g=q s
    · let h : H := ⟨g⁻¹*s,(eqcos g s).mp e⟩
      rw [ite_eq_left e,Finset.sum_eq_single h]
      · simp [h]
      · intro j _ jh; rw [ite_eq_right]; intro e'; apply jh; apply Subtype.ext
        change j.val=g⁻¹*s; rw [←e',inv_mul_cancel_left]
      · simp
    · rw [ite_eq_right e]; apply Finset.sum_eq_zero; intro h _; rw [ite_eq_right]; intro e'; apply e
      apply (eqcos _ _).mpr; have t : s=g*h.val := e'.symm
      rw [t]; simp
  have same (g s : G) : g x=s x ↔ q g=q s := by
    constructor
    · intro e; have C := congrArg (fun v : L => b.repr v g) e
      rw [rep,rep,ite_eq_left rfl] at C; by_contra ne
      rw [ite_eq_right (Ne.symm ne)] at C; exact one_ne_zero C
    · intro e; apply b.repr.injective; ext j; rw [rep,rep,e]
  have stab (g : G) : g x=x ↔ g ∈ H := by
    have e := (same g 1).trans (eqcos g 1); change g x=x ↔ _ at e; simpa using e
  have field : K⟮x⟯=fixedField H := by
    have fix : K⟮x⟯.fixingSubgroup=H := by
      ext g; constructor
      · intro h; apply (stab g).mp
        exact (mem_fixingSubgroup_iff K⟮x⟯ g).mp h x (mem_adjoin_simple_self K x)
      · intro h; apply (mem_fixingSubgroup_iff K⟮x⟯ g).mpr
        have E : g.toAlgHom.comp K⟮x⟯.val = K⟮x⟯.val := by
          apply adjoin_algHom_ext K; rintro _ (rfl); exact (stab g).mpr h
        intro z hz; exact DFunLike.congr_fun E ⟨z,hz⟩
    rw [←fix,IsGalois.fixedField_fixingSubgroup]
  refine ⟨stab,field,?_⟩
  intro normal
  let w (c : G ⧸ H) : fixedField H := ⟨c.out x,by
    intro h; change h.val (c.out x)=c.out x
    change (h.val*c.out) x=c.out x; apply (same _ _).mpr
    exact (eqcos _ _).mpr (by
      simpa [mul_assoc] using normal.conj_mem h.val⁻¹ (H.inv_mem h.2) c.out⁻¹)⟩
  have key (c : G ⧸ H) : q c.out=c := QuotientGroup.out_eq' c
  have li : LinearIndependent K w := by
    rw [Fintype.linearIndependent_iff]; intro f zero c
    have E := congrArg (fun v : fixedField H => b.repr (v:L) c.out) zero
    change b.repr ((fixedField H).val (∑ j, f j • w j)) c.out=b.repr (0:L) c.out at E
    simp only [map_sum,map_smul,map_zero,Finset.sum_apply',Finsupp.zero_apply,Finsupp.smul_apply,
      smul_eq_mul] at E
    change ∑ j, f j*b.repr (j.out x) c.out=0 at E
    simp only [rep,key] at E; simpa using E
  have dim : Fintype.card (G ⧸ H)=finrank K (fixedField H) := by
    rw [finrank_eq_fixingSubgroup_index,fixingSubgroup_fixedField]
    exact Nat.card_eq_fintype_card.symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank li dim,?_⟩
  intro g; rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact (same _ _).mpr (key (q g))

end IntermediateField
