/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RamificationInertia.UnramifiedOfResidueExtension
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import MathlibExt.RingTheory.DiscreteValuationRing.IntegralClosureComplete
import MathlibExt.RingTheory.DiscreteValuationRing.Monogenic
import MathlibExt.NumberTheory.RamificationInertia.MaximalUnramifiedIntegers
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LocalRing.Etale
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.Tactic

/-!
# The residue-order cyclotomic generator over the p-adic numbers

Lift a generator of the multiplicative residue group by Hensel's lemma. It generates
the residue field as an algebra, so in an unramified extension its lift generates the
whole integral closure. All primitive roots of this order generate the same subfield
in the chosen closure. Existence of an unramified extension with prescribed residue
field supplies a starting field without assuming a degree for the marked root.
-/

namespace MathlibExt.NumberTheory
open IntermediateField Polynomial IsLocalRing Module
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]
variable {Ω : Type} [Field Ω] [Algebra ℚ_[p] Ω] [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]
omit hp in
private lemma liftGen (B : Type) [CommRing B] [IsDomain B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] [Finite (ResidueField B)] [CharP (ResidueField B) p]
    (m : ℕ) (hm : m = Nat.card (ResidueField B) - 1) (hm0 : m ≠ 0) (hp0 : ¬ p ∣ m) :
    ∃ b : B, IsPrimitiveRoot b m ∧ ∀ x : ResidueField B, x ≠ 0 → ∃ i, (residue B b) ^ i = x := by
  classical
  let F := ResidueField B
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have ord : IsPrimitiveRoot (u:F) m := by
    apply IsPrimitiveRoot.coe_units_iff.mpr; rw [IsPrimitiveRoot.iff_orderOf,hu,Nat.card_units,hm]
  let poly : B[X] := X^m-1
  obtain ⟨a,ha⟩ := residue_surjective (R := B) (u:F)
  have e : poly.eval a ∈ maximalIdeal B := (residue_eq_zero_iff _).mp (by
    simp [poly,ha,ord.pow_eq_one])
  have der : IsUnit (Ideal.Quotient.mk (maximalIdeal B) (poly.derivative.eval a)) := by
    change IsUnit (residue B (poly.derivative.eval a)); apply isUnit_iff_ne_zero.mpr
    have nz : (m:F)≠0 := fun z ↦ hp0 ((CharP.cast_eq_zero_iff F p m).mp z)
    simpa [poly,Polynomial.derivative_X_pow,ha] using mul_ne_zero nz (pow_ne_zero (m-1) u.ne_zero)
  obtain ⟨b,hb,he⟩ := HenselianRing.is_henselian (I := maximalIdeal B) poly
    (monic_X_pow_sub_C (1:B) hm0) a e der
  have hu' : residue B b=(u:F) := by
    simpa [map_sub,ha,sub_eq_zero] using (residue_eq_zero_iff _).mpr he
  have pow : b^m=1 := by simpa [poly,IsRoot.def,sub_eq_zero] using hb
  refine ⟨b,⟨pow,fun j hj ↦ ord.dvd_of_pow_eq_one _ (by rw [← hu',← map_pow,hj,map_one])⟩,?_⟩
  intro x hx; let unit := Units.mk0 x hx
  have ux : unit ^ Nat.card Fˣ=1 := pow_card_eq_one'
  have H : x^m=1 := by simpa [unit,hm,← Nat.card_units] using congrArg Units.val ux
  let nonzeroM : NeZero m := ⟨hm0⟩
  obtain ⟨i,_,eq⟩ := ord.eq_pow_of_pow_eq_one H; exact ⟨i,hu' ▸ eq⟩

private lemma describeField (E : IntermediateField ℚ_[p] Ω) (hE : IsFiniteUnramified ℤ_[p] E)
    [IsDiscreteValuationRing (integralClosure ℤ_[p] E)]
    [IsLocalHom (algebraMap ℤ_[p] (integralClosure ℤ_[p] E))] :
    Nat.card (ResidueField (integralClosure ℤ_[p] E)) = p ^ (finrank ℚ_[p] E) ∧
      ∃ z : Ω, IsPrimitiveRoot z (p ^ finrank ℚ_[p] E - 1) ∧ adjoin ℚ_[p] {z} = E := by
  let B := integralClosure ℤ_[p] E; let F := ResidueField B
  let finE : FiniteDimensional ℚ_[p] E := hE.1
  let fracE : IsFractionRing B E :=
    integralClosure.isFractionRing_of_finite_extension (A := ℤ_[p]) ℚ_[p] E
  let finB : Module.Finite ℤ_[p] B := IsIntegralClosure.finite ℤ_[p] ℚ_[p] E B
  let faithfulB : FaithfulSMul ℤ_[p] B :=
    (faithfulSMul_iff_algebraMap_injective ℤ_[p] B).mpr fun x y eq ↦ by
      apply IsFractionRing.injective ℤ_[p] ℚ_[p]; apply (algebraMap ℚ_[p] E).injective
      rw [← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] E,
        ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] E]
      exact congrArg Subtype.val eq
  let torsB : Module.IsTorsionFree ℤ_[p] B := Module.isTorsionFree_iff_faithfulSMul.mpr faithfulB
  let freeB : Module.Free ℤ_[p] B := Module.free_of_finite_type_torsion_free'
  let fpB : Algebra.FinitePresentation ℤ_[p] B :=
    Algebra.FinitePresentation.of_finiteType.mp (Module.Finite.finiteType B)
  let unm : Algebra.FormallyUnramified ℤ_[p] B := hE.2
  let et : Algebra.Etale ℤ_[p] B := Algebra.Etale.of_formallyUnramified_of_flat
  let compB : IsAdicComplete (maximalIdeal B) B :=
    IsIntegralClosure.isAdicComplete_of_isAdicComplete (A := ℤ_[p]) (K := ℚ_[p]) (L := E)
  let baseFin : Fintype (ResidueField ℤ_[p]) :=
    Fintype.ofEquiv (ZMod p) (PadicInt.residueField (p := p)).symm.toEquiv
  let cp : CharP (ResidueField ℤ_[p]) p :=
    CharP.of_ringHom_of_ne_zero (PadicInt.residueField (p := p)).symm.toRingHom p hp.out.ne_zero
  let cf : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (ResidueField ℤ_[p]) F) p hp.out.ne_zero
  have deg : finrank (ResidueField ℤ_[p]) F=finrank ℚ_[p] E :=
    (IsLocalRing.finrank_eq_finrank_residueField (R := ℤ_[p]) (S := B)).symm.trans
      (IsFractionRing.finrank_eq ℤ_[p] ℚ_[p] B E).symm
  let resFD : FiniteDimensional (ResidueField ℤ_[p]) F := finite_of_finrank_pos (deg ▸ finrank_pos)
  let finiteF : Fintype F := Fintype.ofEquiv _
    (Module.finBasis (ResidueField ℤ_[p]) F).equivFun.symm.toEquiv
  have card : Nat.card F = p ^ finrank ℚ_[p] E := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ResidueField ℤ_[p]),deg,
      Fintype.card_congr (PadicInt.residueField (p := p)).toEquiv,ZMod.card]
  let m := p^finrank ℚ_[p] E-1
  have pos := Nat.one_lt_pow (finrank_pos (R := ℚ_[p]) (M := E)).ne' hp.out.one_lt
  have pd := dvd_pow (dvd_refl p) (finrank_pos (R := ℚ_[p]) (M := E)).ne'
  have nd : ¬p∣m := by
    intro h; have sub := Nat.dvd_sub pd h
    have one : p^finrank ℚ_[p] E-m=1 := by dsimp [m]; omega
    rw [one] at sub; exact hp.out.not_dvd_one sub
  obtain ⟨b,prim,spans⟩ := liftGen p B m (by rw [card]) (by dsimp [m];omega) nd
  have ad : Algebra.adjoin ℤ_[p] {b} = ⊤ := by
    apply IsDiscreteValuationRing.adjoin_eq_top_of_lift_of_map_maximalIdeal (hE.map_maximalIdeal)
    apply eq_top_iff.mpr; intro x _; by_cases h : x=0
    · simp [h]
    · obtain ⟨i,rfl⟩ := spans x h; exact pow_mem (Algebra.self_mem_adjoin_singleton _ _) _
  let z : Ω := (b.val:E)
  have ip := prim.map_of_injective (f := algebraMap B E) (IsFractionRing.injective B E)
  refine ⟨card,z,ip.map_of_injective (f := E.val) E.val.injective,
    le_antisymm (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr b.val.property)) ?_⟩
  intro x hx; obtain ⟨s,t,_,he⟩ := IsFractionRing.div_surjective B (⟨x,hx⟩:E)
  have mem (u : B) : ((u.val : E):Ω) ∈ adjoin ℚ_[p] {z} := by
    have hu : u ∈ Algebra.adjoin ℤ_[p] {b} := ad ▸ trivial
    induction hu using Algebra.adjoin_induction with
    | mem w hw =>
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact subset_adjoin _ _ (Set.mem_singleton _)
    | algebraMap a =>
      change E.val (algebraMap ℤ_[p] E a) ∈ _
      rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] E]
      exact (adjoin ℚ_[p] {z}).algebraMap_mem (algebraMap ℤ_[p] ℚ_[p] a)
    | add x y _ _ h j => exact add_mem h j
    | mul x y _ _ h j => exact mul_mem h j
  have q := (adjoin ℚ_[p] {z}).div_mem (mem s) (mem t)
  have eqx : ((s.val:E):Ω)/((t.val:E):Ω)=x := congrArg E.val he
  exact eqx ▸ q

/-- **A primitive residue-order root generates the unique unramified p-adic field of degree n.**
All fields are compared inside one algebraically closed overfield. The integer ring used in
the unramified predicate is the actual integral closure of the p-adic integers. The marked
root has minimal polynomial of degree $n$, not just a polynomial annihilating it.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 10, Example 10.19,
p. 7, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes10.pdf>. -/
public theorem padic_unramified_degree_n_from_primitive_residue_order_root [IsAlgClosed Ω]
    (n : ℕ) (hn : 0 < n) (ζ : Ω) (prim : IsPrimitiveRoot ζ (p ^ n - 1)) :
    let E := adjoin ℚ_[p] {ζ}
    IsFiniteUnramified ℤ_[p] E ∧ finrank ℚ_[p] E = n ∧ (minpoly ℚ_[p] ζ).natDegree = n ∧
      minpoly ℚ_[p] ζ ∣ X ^ (p ^ n - 1) - 1 ∧
      ∀ L : IntermediateField ℚ_[p] Ω, IsFiniteUnramified ℤ_[p] L →
        finrank ℚ_[p] L = n → L = E := by
  classical
  intro E; let F := GaloisField p n
  let baseF : Algebra (ResidueField ℤ_[p]) F :=
    ((algebraMap (ZMod p) F).comp (PadicInt.residueField (p := p)).toRingHom).toAlgebra
  let finiteF : Fintype F := Fintype.ofFinite F
  let dimF : FiniteDimensional (ResidueField ℤ_[p]) F := Module.Finite.of_finite
  let fk : Finite (ResidueField ℤ_[p]) :=
    Finite.of_equiv (ZMod p) (PadicInt.residueField (p := p)).symm.toEquiv
  obtain ⟨L,hL,dvr,lcl,⟨ι⟩⟩ :=
    exists_isFiniteUnramified_residueField_algEquiv (A := ℤ_[p]) (K := ℚ_[p]) (Ω := Ω) F
  obtain ⟨c,z,zprim,hz⟩ := describeField p L hL
  have poweq := (Nat.card_congr ι.toEquiv).trans (GaloisField.card p n hn.ne')
  have deg : finrank ℚ_[p] L=n := Nat.pow_right_injective hp.out.one_lt (c.symm.trans poweq)
  have mz : NeZero (p ^ n - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hn.ne' hp.out.one_lt)⟩
  have same {w : Ω} (h : IsPrimitiveRoot w (p ^ n - 1)) : adjoin ℚ_[p] {w}=E := by
    apply le_antisymm
    · obtain ⟨i,_,eq⟩ := prim.eq_pow_of_pow_eq_one h.pow_eq_one
      apply adjoin_le_iff.mpr; rw [Set.singleton_subset_iff,← eq]
      exact pow_mem (subset_adjoin _ _ (Set.mem_singleton ζ)) _
    · obtain ⟨i,_,eq⟩ := h.eq_pow_of_pow_eq_one prim.pow_eq_one
      apply adjoin_le_iff.mpr; rw [Set.singleton_subset_iff,← eq]
      exact pow_mem (subset_adjoin _ _ (Set.mem_singleton w)) _
  rw [deg] at zprim; have eq := hz.symm.trans (same zprim)
  have dE : finrank ℚ_[p] E = n := eq ▸ deg
  have int : IsIntegral ℚ_[p] ζ := ⟨_,monic_X_pow_sub_C (1:ℚ_[p]) mz.out,by simp [prim.pow_eq_one]⟩
  refine ⟨eq ▸ hL,dE,(adjoin.finrank int).symm.trans dE,
    minpoly.dvd ℚ_[p] ζ (by simp [prim.pow_eq_one]),?_⟩
  intro T hT dT; let fd : FiniteDimensional ℚ_[p] T := hT.1
  let dv : IsDiscreteValuationRing (integralClosure ℤ_[p] T) :=
    IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete ℤ_[p] ℚ_[p] T _
  let faithfulT : FaithfulSMul ℤ_[p] (integralClosure ℤ_[p] T) :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr fun x y h ↦ by
      apply IsFractionRing.injective ℤ_[p] ℚ_[p]; apply (algebraMap ℚ_[p] T).injective
      rw [← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] T,
        ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] T]
      exact congrArg Subtype.val h
  let localT : IsLocalHom (algebraMap ℤ_[p] (integralClosure ℤ_[p] T)) :=
    Algebra.IsIntegral.isLocalHom _ _
  obtain ⟨_,w,hw,eqw⟩ := describeField p T hT; rw [dT] at hw; exact eqw.symm.trans (same hw)

end
end MathlibExt.NumberTheory
