/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.BoundedPrisms
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.CategoryTheory.Abelian.Exact


/-!
# Rigidity of maps of bounded prisms

The theorem `idealBaseChange` identifies the image ideal of a map of bounded prisms
with the target ideal. Private lemmas establish the unit criterion for derived completeness
and the local delta-ring obstruction to a proper image ideal.

Reference: Bhatt--Scholze, arXiv:1905.08229v4, Lemma 3.5.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.GeneralPrismaticComparison

open CategoryTheory CategoryTheory.Limits
open MathlibExt.RingTheory MathlibExt.RingTheory.BoundedPrisms
open MathlibExt.RingTheory.DerivedAdicCompleteness

attribute [local instance] HasDerivedCategory.standard

private theorem complete_hom_zero (A : Type) [CommRing A] (x : A)
    (h : IsCompleteAt A (ringObject A) x)
    (g : localizedModule A x ⟶ ModuleCat.of A (ULift.{1} A)) : g = 0 := by
  let S := DerivedCategory.singleFunctor (ModuleCat.{1} A) 0
  have hz := h 0 ((shiftFunctorZero _ ℤ).hom.app _ ≫ S.map g)
  have hg : S.map g = 0 := by
    rw [← cancel_epi ((shiftFunctorZero _ ℤ).hom.app (localizationObject A x)), comp_zero]
    exact hz
  apply S.map_injective
  simpa using hg

private theorem complete_regular (A : Type) [CommRing A] (x : A)
    (h : IsCompleteAt A (ringObject A) x) : IsRegular (1 - x) := by
  let U := (LinearMap.mulLeft A (1 - x)).ker
  have hx (a : U) : x * (a : A) = (a : A) := by
    have ha : (1 - x) * (a : A) = 0 := a.property
    linear_combination -ha
  have hu (s : Submonoid.powers x) :
      IsUnit (algebraMap A (Module.End A U) (s : A)) := by
    have he : algebraMap A (Module.End A U) (s : A) = 1 := by
      ext a
      change (s : A) * (a : A) = (a : A)
      obtain ⟨n, hn⟩ := s.property
      rw [← hn]
      have hp (k : ℕ) : x ^ k * (a : A) = (a : A) := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, mul_assoc, hx, ih]
      exact hp n
    rw [he]
    exact isUnit_one
  have hz (a : U) : (a : A) = 0 := by
    let l : Localization.Away x →ₗ[A] A := U.subtype.comp
      (LocalizedModule.lift (Submonoid.powers x) (LinearMap.toSpanSingleton A U a) hu)
    let g : localizedModule A x ⟶ ModuleCat.of A (ULift.{1} A) := ModuleCat.ofHom
      ((ULift.moduleEquiv : ULift.{1} A ≃ₗ[A] A).symm.toLinearMap.comp
        (l.comp (ULift.moduleEquiv : ULift.{1} (Localization.Away x) ≃ₗ[A]
          Localization.Away x).toLinearMap))
    have hg := complete_hom_zero A x h g
    have ha := congrArg (fun k => (k.hom (ULift.up 1)).down) hg
    change l 1 = 0 at ha
    have h1 : (1 : Localization.Away x) =
        LocalizedModule.mk (1 : A) (1 : Submonoid.powers x) := by
      rw [← map_one (algebraMap A (Localization.Away x)), ← Localization.mk_one_eq_algebraMap]
      rfl
    simp only [l, LinearMap.comp_apply, Submodule.subtype_apply, h1] at ha
    simpa using ha
  constructor
  · exact isLeftRegular_of_non_zero_divisor _ fun a ha => hz ⟨a, ha⟩
  · refine isRightRegular_of_non_zero_divisor _ fun a ha => hz ⟨a, ?_⟩
    change (1 - x) * a = 0
    simpa [mul_comm] using ha

private theorem complete_unit (A : Type) [CommRing A] (x : A)
    (h : IsCompleteAt A (ringObject A) x) : IsUnit (1 - x) := by
  let R := ModuleCat.of A (ULift.{1} A)
  let e := (ULift.moduleEquiv : ULift.{1} A ≃ₗ[A] A)
  let f : R ⟶ R := ModuleCat.ofHom
    (e.symm.toLinearMap.comp ((LinearMap.mulLeft A (1 - x)).comp e.toLinearMap))
  have hf : Function.Injective f := by
    intro a b hab
    apply e.injective
    exact (complete_regular A x h).left (congrArg e hab)
  have : Mono f := (ModuleCat.mono_iff_injective f).mpr hf
  let C : ModuleCat.{1} A := cokernel f
  let q : R ⟶ C := cokernel.π f
  let S := ShortComplex.mk f q (cokernel.condition f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  have hx (c : C) : x • c = c := by
    obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (cokernel.π f)).mp inferInstance c
    have hc := congrArg (fun k => k.hom a) (cokernel.condition f)
    have hfa : f.hom a = a - x • a := by
      apply ULift.ext
      change (1 - x) * a.down = a.down - x * a.down
      ring
    change q.hom (f.hom a) = 0 at hc
    rw [hfa] at hc
    rw [map_sub, map_smul] at hc
    exact (sub_eq_zero.mp hc).symm
  have hu (s : Submonoid.powers x) :
      IsUnit (algebraMap A (Module.End A C) (s : A)) := by
    have he : algebraMap A (Module.End A C) (s : A) = 1 := by
      ext c
      change (s : A) • c = c
      obtain ⟨n, hn⟩ := s.property
      rw [← hn]
      have hp (k : ℕ) : x ^ k • c = c := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, mul_smul, hx, ih]
      exact hp n
    rw [he]
    exact isUnit_one
  let l : Localization.Away x →ₗ[A] C :=
    LocalizedModule.lift (Submonoid.powers x) (q.hom.comp e.symm.toLinearMap) hu
  let g : localizedModule A x ⟶ C := ModuleCat.ofHom
    (l.comp (ULift.moduleEquiv : ULift.{1} (Localization.Away x) ≃ₗ[A]
      Localization.Away x).toLinearMap)
  let F := DerivedCategory.singleFunctor (ModuleCat.{1} A) 0
  have hg : F.map g ≫ hS.singleδ = 0 := by
    let adj := (shiftEquiv' (DerivedCategory (ModuleCat.{1} A)) (-1 : ℤ) 1
      (by decide)).toAdjunction
    have hh := h (-1) ((adj.homEquiv (localizationObject A x) (ringObject A)).symm
      (F.map g ≫ hS.singleδ))
    have hh' := congrArg (adj.homEquiv (localizationObject A x) (ringObject A)) hh
    have hzero : (adj.homEquiv (localizationObject A x) (ringObject A)) 0 = 0 := by
      rw [Adjunction.homEquiv_unit]
      simp [adj]
    exact (Equiv.apply_symm_apply _ _).symm.trans (hh'.trans hzero)
  obtain ⟨k, hk⟩ := hS.singleTriangle.coyoneda_exact₃ hS.singleTriangle_distinguished
    (F.map g) hg
  have hk0 : k = 0 := by
    rw [← cancel_epi ((shiftFunctorZero _ ℤ).hom.app (localizationObject A x)), comp_zero]
    exact h 0 ((shiftFunctorZero _ ℤ).hom.app _ ≫ k)
  have hg0 : g = 0 := by
    apply F.map_injective
    simpa [hk0] using hk
  have hpi (a : ULift.{1} A) : (q.hom) a = 0 := by
    have ha := congrArg (fun k => k.hom (ULift.up (algebraMap A (Localization.Away x) a.down))) hg0
    change l (algebraMap A (Localization.Away x) a.down) = 0 at ha
    change (LocalizedModule.lift (Submonoid.powers x)
      (q.hom.comp e.symm.toLinearMap) hu) (LocalizedModule.mk a.down 1) = 0 at ha
    simpa [e] using ha
  have hpiz : cokernel.π f = 0 := by ext a; exact hpi a
  have : Epi f := Abelian.epi_of_cokernel_π_eq_zero f hpiz
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective f).mp inferInstance (ULift.up 1)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨a.down, ?_⟩
  exact congrArg ULift.down ha

private theorem complete_le_jacobson (A : Type) [CommRing A] (I : Ideal A)
    (h : IsCompleteRing A I) : I ≤ Ring.jacobson A := by
  intro x hx
  rw [Ring.mem_jacobson_iff]
  intro y
  have hu := complete_unit A (-(x * y)) (h _ (I.neg_mem (I.mul_mem_right y hx)))
  simpa only [sub_neg_eq_add, add_comm] using hu

private theorem correction_mem (p : ℕ) (A : Type) [CommRing A]
    (m : Ideal A) (a b : A) (ha : a ∈ m) : DeltaRing.addCorrection p a b ∈ m := by
  rw [DeltaRing.addCorrection_def]
  apply m.neg_mem
  apply m.sum_mem
  intro i hi
  exact m.mul_mem_right _ (m.mul_mem_right _ (m.pow_mem_of_mem ha i (Finset.mem_Ioo.mp hi).1))

private def deltaIdeal (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [DeltaRing p A]
    (m : Ideal A) : Ideal A where
  carrier := {a | a ∈ m ∧ DeltaRing.delta p a ∈ m}
  zero_mem' := by simp
  add_mem' ha hb := ⟨m.add_mem ha.1 hb.1, by
    rw [DeltaRing.delta_add]
    exact m.add_mem (m.add_mem ha.2 hb.2) (correction_mem p A m _ _ ha.1)⟩
  smul_mem' r a ha := ⟨m.mul_mem_left r ha.1, by
    change DeltaRing.delta p (r * a) ∈ m
    rw [DeltaRing.delta_mul]
    exact m.add_mem (m.add_mem (m.mul_mem_left _ ha.2)
      (m.mul_mem_right _ (m.pow_mem_of_mem ha.1 p (Fact.out : p.Prime).pos)))
      (m.mul_mem_left _ ha.2)⟩

private theorem delta_mul_mem (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A]
    [DeltaRing p A] (m : Ideal A) (hp : (p : A) ∈ m) (a b : A)
    (ha : a ∈ m) (hb : b ∈ m) : DeltaRing.delta p (a * b) ∈ m := by
  rw [DeltaRing.delta_mul]
  exact m.add_mem (m.add_mem (m.mul_mem_right _ (m.pow_mem_of_mem ha p (Fact.out : p.Prime).pos))
    (m.mul_mem_right _ (m.pow_mem_of_mem hb p (Fact.out : p.Prime).pos)))
    (m.mul_mem_right _ (m.mul_mem_right _ hp))

private theorem frobenius_mem_deltaIdeal (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A]
    [DeltaRing p A] (m : Ideal A) (hp : (p : A) ∈ m) (a : A)
    (ha : a ∈ deltaIdeal p A m) : DeltaRing.frobenius p A a ∈ deltaIdeal p A m := by
  rw [DeltaRing.frobenius_apply]
  apply (deltaIdeal p A m).add_mem
  · exact (deltaIdeal p A m).pow_mem_of_mem ha p (Fact.out : p.Prime).pos
  · exact ⟨m.mul_mem_left _ ha.2, delta_mul_mem p A m hp _ _ hp ha.2⟩

private theorem delta_natCast (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A]
    [DeltaRing p A] (n : ℕ) : DeltaRing.delta p (n : A) =
      (Int.castRingHom A) (DeltaRing.delta p (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, DeltaRing.delta_add, ih]
    rw [Nat.cast_add, Nat.cast_one, DeltaRing.delta_add]
    simp only [DeltaRing.delta_one, map_add, add_zero]
    rw [DeltaRing.map_addCorrection]
    simp

private theorem delta_prime (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A]
    [DeltaRing p A] : DeltaRing.delta p (p : A) = 1 - (p : A) ^ (p - 1) := by
  rw [delta_natCast p A, DeltaRing.delta_int]
  have hpow : (p : ℤ) ^ p = (p : ℤ) * (p : ℤ) ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  have heq : (p : ℤ) - (p : ℤ) ^ p = (p : ℤ) * (1 - (p : ℤ) ^ (p - 1)) := by
    rw [hpow]
    ring
  rw [heq, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]
  simp

private theorem prime_notMem_deltaIdeal (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A]
    [DeltaRing p A] (m : Ideal A) (hm : m ≠ ⊤) (hp : (p : A) ∈ m) :
    (p : A) ∉ deltaIdeal p A m := by
  intro h
  have hd : 1 - (p : A) ^ (p - 1) ∈ m := by
    simpa only [delta_prime p A] using h.2
  have hpow : (p : A) ^ (p - 1) ∈ m :=
    m.pow_mem_of_mem hp (p - 1) (by
      have := (Fact.out : p.Prime).two_le
      omega)
  exact hm ((Ideal.eq_top_iff_one m).mpr (by simpa using m.add_mem hd hpow))

private theorem exists_delta_notMem (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A]
    [DeltaRing p A] (K m : Ideal A) (hm : m ≠ ⊤) (hp : (p : A) ∈ m)
    (hK : K ≤ m) (hprime : (p : A) ∈ K ⊔ K.map (DeltaRing.frobenius p A)) :
    ∃ a ∈ K, DeltaRing.delta p a ∉ m := by
  by_contra h
  push Not at h
  have hD : K ≤ deltaIdeal p A m := fun a ha => ⟨hK ha, h a ha⟩
  have hφ : K.map (DeltaRing.frobenius p A) ≤ deltaIdeal p A m := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact frobenius_mem_deltaIdeal p A m hp a (hD ha)
  exact prime_notMem_deltaIdeal p A m hm hp ((sup_le hD hφ) hprime)

private theorem delta_mem_of_mem_mul (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A]
    [DeltaRing p A] (m J : Ideal A) (hp : (p : A) ∈ m) (hJ : J ≤ m)
    (a : A) (ha : a ∈ m * J) : DeltaRing.delta p a ∈ m := by
  have h : a ∈ deltaIdeal p A m := by
    refine Submodule.mul_induction_on (C := fun x => x ∈ deltaIdeal p A m) ha ?_ ?_
    · intro x hx y hy
      exact ⟨m.mul_mem_left _ (hJ hy), delta_mul_mem p A m hp x y hx (hJ hy)⟩
    · intro x y hx hy
      exact (deltaIdeal p A m).add_mem hx hy
  exact h.2

private theorem cartier_atPrime (A : Type) [CommRing A] (J : Ideal A)
    (hJ : IsCartierIdeal J) (m : Ideal A) [m.IsMaximal] :
    ∃ e : Localization.AtPrime m,
      J.map (algebraMap A (Localization.AtPrime m)) = Ideal.span {e} := by
  obtain ⟨s, hs, e, _, he⟩ := hJ ⟨m, inferInstance⟩
  let S := Localization.AtPrime m
  have hsu : IsUnit (algebraMap A S s) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff S m s).mpr hs
  let l : Localization.Away s →+* S := IsLocalization.Away.lift s hsu
  have hl : l.comp (algebraMap A (Localization.Away s)) = algebraMap A S :=
    IsLocalization.Away.lift_comp s hsu
  refine ⟨l e, ?_⟩
  rw [← hl, ← Ideal.map_map, he, Ideal.map_span, Set.image_singleton]

private theorem proper_subideal_le_maximal_mul (A : Type) [CommRing A] [IsLocalRing A]
    (K J : Ideal A) (e : A) (hJ : J = Ideal.span {e}) (hK : K ≤ J) (hne : K ≠ J) :
    K ≤ IsLocalRing.maximalIdeal A * J := by
  intro a ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hJ ▸ hK ha)
  have hcu : ¬IsUnit c := by
    intro hu
    have he : e ∈ K := by
      rw [hc] at ha
      exact (Ideal.mul_unit_mem_iff_mem K hu).mp ha
    apply hne
    apply le_antisymm hK
    rw [hJ]
    exact Ideal.span_le.mpr (by simpa using he)
  rw [hc, mul_comm e c]
  exact Ideal.mul_mem_mul ((IsLocalRing.mem_maximalIdeal c).mpr hcu)
    (hJ.symm ▸ Ideal.subset_span (Set.mem_singleton e))

private theorem rigidity_from_jacobson (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A]
    [DeltaRing p A] (K J : Ideal A) (hK : K ≤ J) (hJ : IsCartierIdeal J)
    (hJac : completionIdeal p J ≤ Ring.jacobson A)
    (hprime : (p : A) ∈ K ⊔ K.map (DeltaRing.frobenius p A)) : K = J := by
  apply Ideal.eq_of_localization_maximal
  intro m hm
  have hm' : m.IsMaximal := hm
  have hJm : J ≤ m :=
    (le_sup_right.trans hJac).trans (Ring.jacobson_le_of_isMaximal m)
  have hpI : Ideal.span {(p : A)} ≤ completionIdeal p J := le_sup_left
  have hpm : (p : A) ∈ m :=
    (hJac.trans (Ring.jacobson_le_of_isMaximal m))
      (hpI (Ideal.subset_span (Set.mem_singleton (p : A))))
  let S := Localization.AtPrime m
  let g := algebraMap A S
  obtain ⟨e, he⟩ := cartier_atPrime A J hJ m
  by_contra hne
  have hloc := proper_subideal_le_maximal_mul S (K.map g) (J.map g) e he
    (Ideal.map_mono hK) hne
  obtain ⟨a, ha, hda⟩ := exists_delta_notMem p A K m hm.ne_top hpm (hK.trans hJm) hprime
  have hga : g a ∈ (m * J).map g := by
    rw [Ideal.map_mul, Localization.AtPrime.map_eq_maximalIdeal]
    exact hloc (Ideal.mem_map_of_mem g ha)
  obtain ⟨s, hs, hsa⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl S (m * J) a).mp hga
  have hdsa := delta_mem_of_mem_mul p A m J hpm hJm (s * a) hsa
  have ha' : a ∈ m := hJm (hK ha)
  have hmid : a ^ p * DeltaRing.delta p s ∈ m :=
    m.mul_mem_right _ (m.pow_mem_of_mem ha' p (Fact.out : p.Prime).pos)
  have hlast : (p : A) * DeltaRing.delta p s * DeltaRing.delta p a ∈ m :=
    m.mul_mem_right _ (m.mul_mem_right _ hpm)
  have heq : DeltaRing.delta p (s * a) -
      (a ^ p * DeltaRing.delta p s + (p : A) * DeltaRing.delta p s * DeltaRing.delta p a) =
      s ^ p * DeltaRing.delta p a := by
    rw [DeltaRing.delta_mul]
    ring
  have hd : s ^ p * DeltaRing.delta p a ∈ m :=
    heq ▸ m.sub_mem hdsa (m.add_mem hmid hlast)
  have hmp : m.IsPrime := inferInstance
  exact hda ((hmp.mem_or_mem hd).resolve_left (fun h => hs (hmp.mem_of_pow_mem p h)))

private theorem map_frobenius_comm (p : ℕ) [Fact p.Prime] (P Q : Prism.{0} p)
    (f : P ⟶ Q) :
    (P.ideal.map (DeltaRing.frobenius p P.ring)).map f.hom =
      (P.ideal.map f.hom).map (DeltaRing.frobenius p Q.ring) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  ext a
  simp only [RingHom.comp_apply]
  exact Hom.frobenius p f a

private theorem image_p_mem (p : ℕ) [Fact p.Prime] (P Q : Prism.{0} p) (f : P ⟶ Q) :
    (p : Q.ring) ∈ P.ideal.map f.hom ⊔
      (P.ideal.map f.hom).map (DeltaRing.frobenius p Q.ring) := by
  have hmem := Ideal.mem_map_of_mem f.hom P.p_mem
  rw [Ideal.map_sup, map_frobenius_comm p P Q f, map_natCast] at hmem
  exact hmem

/-- Rigidity of maps of bounded prisms (Bhatt–Scholze, Lemma 3.5): for a prime $p$ and a map of
bounded prisms $f : (A, I) → (B, J)$, the ideal $J$ is generated by the image of $I$, that is
$f(I)B = J$. -/
public theorem idealBaseChange
    (p : ℕ) [Fact p.Prime] (P Q : Prism.{0} p) (f : P ⟶ Q) :
    P.ideal.map f.hom = Q.ideal := by
  exact rigidity_from_jacobson p Q.ring (P.ideal.map f.hom) Q.ideal f.ideal Q.cartier
    (complete_le_jacobson Q.ring (completionIdeal p Q.ideal) Q.complete) (image_p_mem p P Q f)

end MathlibExt.AlgebraicGeometry.GeneralPrismaticComparison
