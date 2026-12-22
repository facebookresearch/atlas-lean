/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic

/-! # A reducible septic with a transposition and a five-cycle -/

namespace MetaMathlibExt
open Polynomial Ideal NumberField Module Equiv
open scoped NumberField
private lemma residueOrder {F : ℤ[X]} (hm : F.Monic) (sep : (F.map (Int.castRingHom ℚ)).Separable)
    (p : ℕ) [Fact p.Prime] :
    ∃ σ : (F.map (Int.castRingHom ℚ)).Gal, ∀ g : (ZMod p)[X], Irreducible g →
      g ∣ F.map (Int.castRingHom (ZMod p)) → g.natDegree ∣ orderOf σ := by
  classical
  let f := F.map (Int.castRingHom ℚ); let L := f.SplittingField; let G := L ≃ₐ[ℚ] L
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L := IsGalois.of_separable_splitting_field sep
  let P : Ideal ℤ := Ideal.span {(p:ℤ)}; let := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q,mQ,lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let := mQ; let := lies; let := mQ.isPrime; let := Ideal.Quotient.field Q
  let := Ideal.Quotient.field P
  let T := (𝓞 L) ⧸ Q; let B := ℤ ⧸ P
  have equiv := Int.quotientSpanNatEquivZMod p
  let := Fintype.ofEquiv (ZMod p) equiv.symm.toEquiv
  have cardB : Fintype.card B=p := by rw [Fintype.card_congr equiv.toEquiv,ZMod.card]
  have qnz : Q ≠ ⊥ := by
    have hp := Ideal.map_le_of_le_comap (Q.over_def P).le
    intro h; rw [h] at hp; simp [P,Ideal.map_span,NeZero.ne p] at hp
  let := Fintype.ofFinite T
  let := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 L) ℚ L
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic B T
  obtain ⟨a,ha⟩ := Ideal.Quotient.stabilizerHom_surjective G P Q τ
  refine ⟨a.val,?_⟩
  let z : ZMod p →+* T := (algebraMap B T).comp equiv.symm.toRingHom
  let : Algebra (ZMod p) T := z.toAlgebra
  have spL : ((F.map (algebraMap ℤ (𝓞 L))).map (algebraMap (𝓞 L) L)).Splits := by
    convert SplittingField.splits f using 1
    simp only [f,Polynomial.map_map,←IsScalarTower.algebraMap_eq]; congr 1
  have spO := spL.of_splits_algebraMap (by
    intro x hx; refine ⟨⟨x,F,hm,?_⟩,rfl⟩
    have H := aeval_eq_zero_of_mem_rootSet hx
    simp only [aeval_def,eval₂_map] at H ⊢
    convert H using 2; exact Subsingleton.elim _ _)
  have red : ((F.map (Int.castRingHom (ZMod p))).map z).Splits := by
    convert spO.map (Ideal.Quotient.mk Q) using 1; simp only [Polynomial.map_map]; congr 1
    exact Subsingleton.elim _ _
  intro g irr dvd
  have sp := red.of_dvd (map_ne_zero (hm.map _).ne_zero) (map_dvd z dvd)
  have d := irr.natDegree_dvd_finrank (L := T) sp
  have Bdim : finrank (ZMod p) T = finrank B T := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    calc
      p^finrank (ZMod p) T = Fintype.card T := by
        simpa using (Module.card_eq_pow_finrank (K := ZMod p) (V := T)).symm
      _ = p^finrank B T := by
        simpa only [cardB] using (Module.card_eq_pow_finrank (K := B) (V := T))
  have r := orderOf_map_dvd (Ideal.Quotient.stabilizerHom Q P G) a
  rw [ha,FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] at r
  exact (Bdim ▸ d).trans (r.trans (dvd_of_eq (Subgroup.orderOf_coe a).symm))


private abbrev q {R : Type*} [Ring R] (x : R) := x^2-x+2
private abbrev g {R : Type*} [Ring R] (x : R) := x^5+x^4-x^3-3*x^2-x+5
private lemma small : Irreducible (q (X:(ZMod 3)[X])) ∧ Irreducible (g (X:(ZMod 3)[X])) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  constructor
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (q (X:(ZMod 3)[X])).natDegree=2 by dsimp [q]; compute_degree!]; decide
    · intro x; simp only [q,IsRoot,eval_add,eval_sub,eval_pow,eval_X,eval_ofNat]; revert x; decide
  · let F := g (X:(ZMod 3)[X]); have d : F.natDegree=5 := by dsimp [F,g]; compute_degree!
    have nz : F≠0 := fun H ↦ by simp [H] at d
    have cop : IsCoprime F (X^9-X) := by
      use 2+X^3+2*X^4+2*X^5+2*X^7+2*X^8,1+2*X^3+X^4
      dsimp [F,g]; have ch : (3:(ZMod 3)[X])=0 := CharP.cast_eq_zero _ 3
      linear_combination (3-X-2*X^2+X^3+3*X^4+2*X^5-3*X^6+X^7+3*X^8-X^9-
        2*X^10+2*X^12+X^13)*ch
    apply (irreducible_iff_lt_natDegree_lt nz (F.not_isUnit_of_natDegree_pos (by omega))).mpr
    intro h mon deg dv; rw [Finset.mem_Ioc,d] at deg
    obtain ⟨v,ir,D⟩ := WfDvdMonoid.exists_irreducible_factor (h.not_isUnit_of_natDegree_pos deg.1)
      mon.ne_zero
    have le := natDegree_le_of_dvd D mon.ne_zero; have pos := Irreducible.natDegree_pos ir
    have ub : v.natDegree≤2 := by omega
    have div : v.natDegree∣2 := by interval_cases h : v.natDegree <;> decide
    have dvd := (ir.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=2)).mp div
    exact ir.not_isUnit (cop.isUnit_of_dvd' (D.trans dv)
      (by simpa [Nat.card_eq_fintype_card] using dvd))
private lemma parts (m : Multiset ℕ) (sum : m.sum ≤ 7) (pos : ∀ x ∈ m, 1 < x)
    (two : 2 ∣ m.lcm) (five : 5 ∣ m.lcm) : m={2,5} := by
  have exists_dvd (p : ℕ) (hp : p.Prime) (s : Multiset ℕ) (h : p∣s.lcm) : ∃ x∈s, p∣x := by
    induction s using Multiset.induction with
    | empty => simp [hp.not_dvd_one] at h
    | cons a s ih =>
      rw [Multiset.lcm_cons,lcm_eq_nat_lcm] at h
      rcases hp.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul ..)) with H|H
      · exact ⟨a,by simp,H⟩
      · obtain ⟨b,B,D⟩ := ih H; exact ⟨b,by simp [B],D⟩
  obtain ⟨x,H,X⟩ := exists_dvd 5 (by decide) m five
  have sz := Multiset.le_sum_of_mem H; have gt := pos x H
  have eq : x=5 := by omega
  subst x; obtain ⟨y,T,Y⟩ := exists_dvd 2 (by decide) m two
  have y5 : y≠5 := by omega
  have T' : y∈m.erase 5 := (Multiset.mem_erase_of_ne y5).mpr T
  have W := Multiset.sum_erase H; have yb := Multiset.le_sum_of_mem T'; have yp := pos y T
  have ye : y=2 := by omega
  subst y; have Z : ((m.erase 5).erase 2).sum=0 := by have U := Multiset.sum_erase T'; omega
  have empty : (m.erase 5).erase 2=0 := by
    by_contra h; obtain ⟨u,U⟩ := Multiset.exists_mem_of_ne_zero h
    have L := pos u (Multiset.erase_subset _ _ (Multiset.erase_subset _ _ U))
    have N := Multiset.le_sum_of_mem U; omega
  rw [← Multiset.cons_erase H,← Multiset.cons_erase T',empty]; decide
private lemma cycleProfile (σ : Perm (Fin 7)) (a : 2 ∣ orderOf σ) (b : 5 ∣ orderOf σ) :
    σ.cycleType={2,5} ∧ (σ^2).cycleType={5} ∧ (σ^5).cycleType={2} := by
  let t := swap (0:Fin 7) 1; let c := ([2,3,4,5,6] : List (Fin 7)).formPerm
  have ct : t.cycleType={2} := Perm.isSwap_iff_cycleType.mp ⟨0,1,by decide,rfl⟩
  have cc : c.IsCycle := List.isCycle_formPerm (by decide) (by decide)
  have order : orderOf c=5 := cc.orderOf.trans (by decide +kernel)
  have cd : t.Disjoint c := (show ∀ i : Fin 7, t i=i ∨ c i=i by decide +kernel)
  have type := parts σ.cycleType (by simpa using σ.sum_cycleType_le)
    (fun _ ↦ σ.one_lt_of_mem_cycleType)
    (σ.lcm_cycleType ▸ a) (σ.lcm_cycleType ▸ b)
  have h : IsConj σ (t*c) := Perm.isConj_iff_cycleType_eq.mpr (by
    rw [type,cd.cycleType_mul,ct,cc.cycleType]; decide +kernel)
  refine ⟨type,(Perm.isConj_iff_cycleType_eq.mp (h.pow 2)).trans ?_,
    (Perm.isConj_iff_cycleType_eq.mp (h.pow 5)).trans ?_⟩
  · have C : (c^2).IsCycle := cc.pow_iff.mpr (by rw [order]; decide)
    rw [cd.commute.mul_pow,show t^2=1 by decide +kernel,one_mul,C.cycleType]; decide +kernel
  · rw [cd.commute.mul_pow,← order,pow_orderOf_eq_one,mul_one,order,show t^5=t by decide +kernel,ct]

open Classical in
/-- **A reducible rational septic has a transposition and a five-cycle but not the full group.**
Let $P=X^7-7X+10$ over $\mathbb Q$ and let $L$ be its splitting field. Then
$P=(X^2-X+2)(X^5+X^4-X^3-3X^2-X+5)$ with both factors irreducible over $\mathbb Q$; the
quadratic factor has $2$ roots in $L$ and the quintic factor has $5$. For every root $x$ of $P$ in
$L$, the set of images of $x$ under the $\mathbb Q$-automorphisms of $L$ is the root set of the
factor that vanishes at $x$, so the two orbits are the quadratic and quintic root sets, of sizes
$2$ and $5$. For some numbering of the seven roots, some element of the Galois group of $P$ acts
on them with cycle type $(2,5)$; its square has cycle type $(5)$ and its fifth power has cycle
type $(2)$. The action of the Galois group of $P$ on its seven roots is not onto the group of all
permutations of the roots.

Source: K. Conrad, [*Recognizing Galois groups Sₙ and Aₙ*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisSnAn.pdf),
Example 2.5, p. 3; [*Galois groups over ℚ and factorizations mod p*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/galois-Q-factor-mod-p.pdf),
Theorem 1, p. 1. Irreducibility, reduction and orbit certificates are derived here. -/
public theorem a_reducible_septic_with_a_transposition_and_a_five_cycle :
    let P : ℚ[X] := X^7-7*X+10; let Q : ℚ[X] := X^2-X+2; let G : ℚ[X] := X^5+X^4-X^3-3*X^2-X+5
    let L := P.SplittingField
    letI : Fact ((P.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits P⟩
    P=Q*G ∧ Irreducible Q ∧ Irreducible G ∧ (Q.rootSet L).ncard=2 ∧ (G.rootSet L).ncard=5 ∧
    (∀ x∈P.rootSet L, Set.range (fun σ : L ≃ₐ[ℚ] L ↦ σ x)=
      (if x∈Q.rootSet L then Q.rootSet L else G.rootSet L)) ∧
    (∃ (e : P.rootSet L ≃ Fin 7) (σ : P.Gal), let τ := e.permCongr (Gal.galActionHom P L σ)
      τ.cycleType={2,5} ∧ (τ^2).cycleType={5} ∧ (τ^5).cycleType={2}) ∧
      ¬Function.Surjective (Gal.galActionHom P L) := by
  classical
  -- Modulo `3`, `P` factors into distinct irreducibles of degrees `2` and `5`.
  let P : ℚ[X] := X^7-7*X+10; let Q := q (X:ℚ[X]); let G := g (X:ℚ[X]); let L := P.SplittingField
  let _ : Fact ((P.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits P⟩
  let dg := (show G.natDegree=5 by dsimp [G,g]; compute_degree!)
  let dq := (show Q.natDegree=2 by dsimp [Q,q]; compute_degree!)
  let mq : Q.Monic := by dsimp [Q,q]; monicity!
  let mg : G.Monic := by dsimp [G,g]; monicity!
  have iq : Irreducible Q := by
    have h : (q (X:ℤ[X])).Monic := by dsimp [q]; monicity!
    simpa [Q,q] using (h.irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp
      (Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ h
        (by simpa [q] using small.1))
  have ig : Irreducible G := by
    have h : (g (X:ℤ[X])).Monic := by dsimp [g]; monicity!
    simpa [G,g] using (h.irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp
      (Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ h
        (by simpa [g] using small.2))
  have fac : P=Q*G := by dsimp [P,Q,G,g,q]; ring
  have nz : P≠0 := fac ▸ mul_ne_zero iq.ne_zero ig.ne_zero
  have sep : P.Separable := by
    rw [fac]; apply iq.separable.mul ig.separable; apply iq.coprime_iff_not_dvd.mpr; intro dv
    have ub := natDegree_le_of_dvd (iq.associated_of_dvd ig dv).dvd' iq.ne_zero; omega
  have sq := (SplittingField.splits P).of_dvd (map_ne_zero nz) (map_dvd _ (fac ▸ dvd_mul_right Q G))
  have sg := (SplittingField.splits P).of_dvd (map_ne_zero nz) (map_dvd _ (fac ▸ dvd_mul_left G Q))
  have normal := IsGalois.of_separable_splitting_field (E:=L) sep
  have qa : (Q.rootSet L).ncard=2 := by rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree iq.separable sq,dq]
  have ga : (G.rootSet L).ncard=5 := by rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree ig.separable sg,dg]
  have orbit (f : ℚ[X]) (ir : Irreducible f) (hm : f.Monic) (x : L) (hx : x∈f.rootSet L) :
      Set.range (fun σ : L ≃ₐ[ℚ] L ↦ σ x)=f.rootSet L := by
    have m := (minpoly.eq_of_irreducible_of_monic ir (aeval_eq_zero_of_mem_rootSet hx) hm).symm
    ext y; constructor
    · rintro ⟨σ,rfl⟩; rw [mem_rootSet_of_ne ir.ne_zero,← m]
      exact minpoly.aeval_algHom ℚ σ.toAlgHom x
    · intro hy; apply IsConjRoot.exists_algEquiv (K:=ℚ); change minpoly ℚ y=minpoly ℚ x
      rw [m]
      exact (minpoly.eq_of_irreducible_of_monic ir (aeval_eq_zero_of_mem_rootSet hy) hm).symm
  have union : P.rootSet L=Q.rootSet L∪G.rootSet L := by
    ext x; rw [mem_rootSet_of_ne nz,Set.mem_union,
      mem_rootSet_of_ne iq.ne_zero,
      mem_rootSet_of_ne ig.ne_zero]; rw [show aeval x P=aeval x Q*aeval x G from
        (congrArg (aeval x) fac).trans (map_mul ..),mul_eq_zero]
  have ca : Fintype.card (P.rootSet L)=7 := by
    rw [card_rootSet_eq_natDegree sep (SplittingField.splits P),
    fac,natDegree_mul iq.ne_zero ig.ne_zero,dq,dg]
  refine ⟨fac,iq,ig,qa,ga,?_,?_,?_⟩
  · intro x hx; split_ifs with H
    · exact orbit Q iq mq x H
    · have U : x ∈ Q.rootSet L ∪ G.rootSet L := union ▸ hx
      exact orbit G ig mg x (U.resolve_left H)
  · let e := Fintype.equivFinOfCardEq ca
    let π := e.permCongrHom.toMonoidHom.comp (Gal.galActionHom P L)
    have inj := e.permCongrHom.injective.comp (Gal.galActionHom_injective P L)
    let F : ℤ[X] := X^7-7*X+10; have fq : F.map (Int.castRingHom ℚ)=P := by simp [P,F]
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have red : F.map (Int.castRingHom (ZMod 3))=q X*g X := by simp [F,q,g]; ring
    obtain ⟨σ,D⟩ := residueOrder (show F.Monic by dsimp [F]; monicity!) (fq ▸ sep) 3
    have a := D _ small.1 (red ▸ dvd_mul_right ..); have b := D _ small.2 (red ▸ dvd_mul_left ..)
    rw [show (q (X:(ZMod 3)[X])).natDegree=2 by dsimp [q]; compute_degree!] at a
    rw [show (g (X:(ZMod 3)[X])).natDegree=5 by dsimp [g]; compute_degree!] at b
    revert σ; rw [fq]; intro σ _ a b; refine ⟨e,σ,?_⟩
    exact cycleProfile (π σ) ((orderOf_injective π inj σ).symm ▸ a)
      ((orderOf_injective π inj σ).symm ▸ b)
  · intro onto
    obtain ⟨x,X⟩ := Set.nonempty_of_ncard_ne_zero (s:=Q.rootSet L) (by omega)
    obtain ⟨y,Y⟩ := Set.nonempty_of_ncard_ne_zero (s:=G.rootSet L) (by omega)
    let u : P.rootSet L := ⟨x,union ▸ Or.inl X⟩; let v : P.rootSet L := ⟨y,union ▸ Or.inr Y⟩
    obtain ⟨σ,H⟩ := onto (swap u v); obtain ⟨τ,rfl⟩ := Gal.restrict_surjective P L σ
    have eq := congrArg Subtype.val (DFunLike.congr_fun H u); rw [Gal.galActionHom_restrict,
      swap_apply_left] at eq
    have J : y∈Q.rootSet L := by rw [← orbit Q iq mq x X]; exact ⟨τ,eq⟩
    have same := (minpoly.eq_of_irreducible_of_monic iq (aeval_eq_zero_of_mem_rootSet J) mq).trans
      (minpoly.eq_of_irreducible_of_monic ig (aeval_eq_zero_of_mem_rootSet Y) mg).symm
    have := congrArg Polynomial.natDegree same; omega

end MetaMathlibExt
