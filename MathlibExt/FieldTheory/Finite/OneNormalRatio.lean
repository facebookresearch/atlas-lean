/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import MathlibExt.FieldTheory.FiniteFieldNormalBasis

/-!
# The ratio of normal and one-normal elements

Frobenius acts as multiplication by the root of $X^n-1$ in its polynomial quotient. When the
Frobenius orbit span has codimension one, its annihilator is $g_a=(X^n-1)/(X-a)$. We count lifts
of units modulo $g_a$ to units modulo $X^n-1$.
-/

namespace FiniteField.OneNormalRatio

open _root_.Polynomial Module

private theorem exists_frob_equiv (K L : Type*) [Field K] [Fintype K] [Field L] [Finite L]
    [Algebra K L] :
    ∃ e : AdjoinRoot ((X : K[X]) ^ finrank K L - 1) ≃ₗ[K] L,
      ∀ z, e (AdjoinRoot.root _ * z) = (e z) ^ Fintype.card K := by
  classical
  let _ := Fintype.ofFinite L
  let n := finrank K L
  let q := Fintype.card K
  let p : K[X] := X ^ n - 1
  have hn : 0 < n := Module.finrank_pos
  have hm : p.Monic := by simpa [p] using monic_X_pow_sub_C (1 : K) hn.ne'
  have hd : p.natDegree = n := by simpa [p] using natDegree_X_pow_sub_C (n := n) (1 : K)
  let a : Basis (Fin n) K (AdjoinRoot p) :=
    (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hd)
  have ha (i : Fin n) : a i = AdjoinRoot.root p ^ (i : ℕ) := by
    rw [show a i = _ from Basis.reindex_apply .., PowerBasis.basis_eq_pow]
    rfl
  obtain ⟨β, hβ⟩ := MetaMathlibExt.exists_normalBasis_finiteField K L
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  have hσ : Function.Bijective (fun i : Fin n => σ ^ (i : ℕ)) :=
    FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L
  have hli : LinearIndependent K (fun i : Fin n => β ^ (q ^ (i : ℕ))) := by
    simpa only [Function.comp_def, AlgEquiv.coe_pow, σ,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, q] using
      hβ.comp (fun i : Fin n => σ ^ (i : ℕ)) hσ.injective
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp [n])
  have hb : ⇑b = fun i : Fin n => β ^ (q ^ (i : ℕ)) :=
    coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  let e := a.equiv b (Equiv.refl _)
  have he (j : ℕ) (hj : j < n) : e (AdjoinRoot.root p ^ j) = β ^ (q ^ j) := by
    simpa only [e, ha, hb, Equiv.refl_apply] using a.equiv_apply b (Equiv.refl _) (i := ⟨j, hj⟩)
  have hroot : AdjoinRoot.root p ^ n = 1 := by
    apply sub_eq_zero.mp
    simpa only [p, map_sub, map_pow, AdjoinRoot.mk_X, map_one] using AdjoinRoot.mk_self (f := p)
  have hwrap : β ^ (q ^ n) = β := by
    have hcard : Fintype.card L = q ^ n := Module.card_eq_pow_finrank
    rw [← hcard, FiniteField.pow_card]
  refine ⟨e, ?_⟩
  have h : e.toLinearMap.comp (LinearMap.mulLeft K (AdjoinRoot.root p)) =
      σ.toLinearMap.comp e.toLinearMap := by
    apply a.ext
    intro i
    change e (AdjoinRoot.root p * a i) = (e (a i)) ^ q
    rw [ha, ← pow_succ', he _ i.isLt, ← pow_mul, ← pow_succ]
    by_cases hi : (i : ℕ) + 1 < n
    · exact he _ hi
    · have hlast : (i : ℕ) + 1 = n := by have := i.isLt; omega
      rw [hlast, hroot, hwrap]
      simpa using he 0 hn
  exact fun z => LinearMap.congr_fun h z

private def HasAnn {K : Type*} [Field K] (f h : K[X]) (x : AdjoinRoot f) : Prop :=
  ∀ p : K[X], AdjoinRoot.mk f p * x = 0 ↔ h ∣ p

private theorem existsUnique_ann {K : Type*} [Field K] {f : K[X]} (hf : f.Monic)
    (x : AdjoinRoot f) : ∃! h : K[X], h.Monic ∧ h ∣ f ∧ HasAnn f h x := by
  classical
  let I : Ideal K[X] := {
    carrier := {p | AdjoinRoot.mk f p * x = 0}
    zero_mem' := by simp
    add_mem' := by
      intro p q hp hq
      change AdjoinRoot.mk f (p + q) * x = 0
      rw [map_add, add_mul, hp, hq, add_zero]
    smul_mem' := by
      intro a p hp
      change AdjoinRoot.mk f (a * p) * x = 0
      rw [map_mul, mul_assoc, hp, mul_zero] }
  let g := Submodule.IsPrincipal.generator I
  have hg (p : K[X]) : AdjoinRoot.mk f p * x = 0 ↔ g ∣ p :=
    Submodule.IsPrincipal.mem_iff_generator_dvd I
  have hgf : g ∣ f := (hg f).mp (by simp)
  have hg0 : g ≠ 0 := fun e => hf.ne_zero (by simpa [e] using hgf)
  let h := normalize g
  have hm : h.Monic := monic_normalize hg0
  have ha : HasAnn f h x := fun p => (hg p).trans normalize_dvd_iff.symm
  refine ⟨h, ⟨hm, normalize_dvd_iff.mpr hgf, ha⟩, ?_⟩
  rintro k ⟨hk, _, hka⟩
  apply eq_of_monic_of_associated hk hm (associated_of_dvd_dvd ?_ ?_)
  · exact (hka h).mp ((ha h).mpr dvd_rfl)
  · exact (ha k).mp ((hka k).mpr dvd_rfl)

private theorem span_dim {K : Type*} [Field K] {f h : K[X]} (hh : h.Monic)
    (x : AdjoinRoot f) (hx : HasAnn f h x) :
    finrank K (Submodule.span K (Set.range (fun i : ℕ => AdjoinRoot.root f ^ i * x))) =
      h.natDegree := by
  let L : K[X] →ₗ[K] AdjoinRoot f :=
    (LinearMap.mulRight K x).comp (AdjoinRoot.mkₐ f).toLinearMap
  let I : Ideal K[X] := Ideal.span {h}
  have hker : I.restrictScalars K ≤ LinearMap.ker L := fun p hp =>
    (hx p).2 (Ideal.mem_span_singleton.mp hp)
  let F : AdjoinRoot h →ₗ[K] AdjoinRoot f :=
    ((I.restrictScalars K).liftQ L hker).comp
      (Submodule.Quotient.restrictScalarsEquiv K I).symm.toLinearMap
  have hmk (p : K[X]) : F (AdjoinRoot.mk h p) = AdjoinRoot.mk f p * x := rfl
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    exact AdjoinRoot.mk_eq_zero.mpr ((hx p).1 (by rwa [hmk] at hy))
  have hpow (i : ℕ) : F (AdjoinRoot.root h ^ i) = AdjoinRoot.root f ^ i * x := by
    simpa only [map_pow, AdjoinRoot.mk_X] using hmk (X ^ i)
  let S := Submodule.span K (Set.range (fun i : ℕ => AdjoinRoot.root f ^ i * x))
  have hrange : LinearMap.range F = S := by
    apply le_antisymm
    · rw [← Submodule.map_top, Submodule.map_le_iff_le_comap,
        ← (AdjoinRoot.powerBasis' hh).basis.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change F ((AdjoinRoot.powerBasis' hh).basis i) ∈ S
      rw [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen, hpow]
      exact Submodule.subset_span ⟨i.val, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨AdjoinRoot.root h ^ i, hpow i⟩
  change finrank K S = h.natDegree
  rw [← hrange, ← (LinearEquiv.ofInjective F hinj).finrank_eq]
  exact (AdjoinRoot.powerBasis' hh).finrank

private theorem card_hasAnn {K : Type*} [Field K] [Finite K] {f h : K[X]}
    (hf : f.Monic) (hh : h.Monic) (hd : h ∣ f) :
    Nat.card {x : AdjoinRoot f // HasAnn f h x} = Nat.card (AdjoinRoot h)ˣ := by
  classical
  obtain ⟨d, rfl⟩ := hd
  have hd0 : d ≠ 0 := right_ne_zero_of_mul hf.ne_zero
  -- Multiplication by d identifies residues modulo h with multiples of d modulo h*d.
  have scaled_eq (a b : K[X]) :
      AdjoinRoot.mk (h * d) (a * d) = AdjoinRoot.mk (h * d) (b * d) ↔
      AdjoinRoot.mk h a = AdjoinRoot.mk h b := by
    rw [AdjoinRoot.mk_eq_mk, AdjoinRoot.mk_eq_mk, ← sub_mul, mul_dvd_mul_iff_right hd0]
  let scale (y : AdjoinRoot h) := AdjoinRoot.mk (h * d) (AdjoinRoot.modByMonicHom hh y * d)
  have scale_mk (p : K[X]) : scale (AdjoinRoot.mk h p) = AdjoinRoot.mk (h * d) (p * d) :=
    (scaled_eq _ _).2 (AdjoinRoot.mk_leftInverse hh _)
  have scale_inj : Function.Injective scale := by
    intro a b hab
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
    rw [scale_mk, scale_mk] at hab
    exact (scaled_eq _ _).1 hab
  have kill_iff (p : K[X]) (y : AdjoinRoot h) :
      AdjoinRoot.mk (h * d) p * scale y = 0 ↔ AdjoinRoot.mk h p * y = 0 := by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [scale_mk, ← map_mul, ← map_mul, ← mul_assoc, AdjoinRoot.mk_eq_zero,
      AdjoinRoot.mk_eq_zero, mul_dvd_mul_iff_right hd0]
  have image_iff (x : AdjoinRoot (h * d)) :
      (∃ y, scale y = x) ↔ AdjoinRoot.mk (h * d) h * x = 0 := by
    constructor
    · rintro ⟨y, rfl⟩
      exact (kill_iff h y).2 (by rw [AdjoinRoot.mk_self, zero_mul])
    · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [← map_mul, AdjoinRoot.mk_eq_zero, mul_dvd_mul_iff_left hh.ne_zero]
      rintro ⟨q, rfl⟩
      exact ⟨AdjoinRoot.mk h q, (scale_mk q).trans (congrArg _ (mul_comm q d))⟩
  -- Exact annihilator means multiplication by y has trivial kernel. On this finite
  -- quotient that makes multiplication bijective, even when the quotient is the zero ring.
  let : Finite (AdjoinRoot h) :=
    Finite.of_injective _ (AdjoinRoot.powerBasisAux' hh).equivFun.injective
  have exact_iff (y : AdjoinRoot h) : HasAnn (h * d) h (scale y) ↔ IsUnit y := by
    rw [IsUnit.isUnit_iff_mulRight_bijective, ← Finite.injective_iff_bijective]
    constructor
    · intro hy a b hab
      obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (a - b)
      apply sub_eq_zero.mp
      rw [← hp, AdjoinRoot.mk_eq_zero]
      apply (hy p).1 ((kill_iff p y).2 ?_)
      rw [hp, sub_mul, sub_eq_zero]
      exact hab
    · intro hinj p
      rw [kill_iff, ← AdjoinRoot.mk_eq_zero]
      exact ⟨fun hp => hinj (hp.trans (zero_mul y).symm), fun hp => by rw [hp, zero_mul]⟩
  let push (u : (AdjoinRoot h)ˣ) : {x // HasAnn (h * d) h x} :=
    ⟨scale u, (exact_iff u).2 u.isUnit⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective push ?_)
  constructor
  · intro u v huv
    exact Units.ext (scale_inj (congrArg Subtype.val huv))
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := (image_iff x).2 ((hx h).2 (dvd_refl h))
    obtain ⟨u, hu⟩ := (exact_iff y).1 hx
    exact ⟨u, Subtype.ext (congrArg scale hu)⟩

private abbrev DSet {K : Type*} [Field K] (f : K[X]) (d : ℕ) :=
  {h : K[X] // h.Monic ∧ h ∣ f ∧ h.natDegree = d}

private theorem finite_DSet {K : Type*} [Field K] [Finite K] (f : K[X]) (d : ℕ) :
    Finite (DSet f d) := by
  let e := (monicEquivDegreeLT (R := K) d).trans (degreeLTEquiv K d).toEquiv
  let embed (h : DSet f d) := e ⟨h.val, h.2.1, h.2.2.2⟩
  apply Finite.of_injective embed
  intro x y he
  exact Subtype.ext (congrArg (fun z : {g : K[X] // g.Monic ∧ g.natDegree = d} => z.val)
    (e.injective he))

private noncomputable abbrev cyclicDim {K : Type*} [Field K] (f : K[X]) (x : AdjoinRoot f) :=
  finrank K (Submodule.span K (Set.range fun i : ℕ => AdjoinRoot.root f ^ i * x))

private theorem quotient_count {K : Type*} [Field K] [Finite K] {f : K[X]} (hf : f.Monic)
    (d : ℕ) : Nat.card {x : AdjoinRoot f // cyclicDim f x = d} =
      ∑ᶠ h : DSet f d, Nat.card (AdjoinRoot h.val)ˣ := by
  classical
  let A := AdjoinRoot f
  let D := DSet f d
  let Z := {x : A // cyclicDim f x = d}
  let tag (x : A) := (existsUnique_ann hf x).exists.choose
  have ht (x : A) : (tag x).Monic ∧ tag x ∣ f ∧ HasAnn f (tag x) x :=
    (existsUnique_ann hf x).exists.choose_spec
  have hdim (x : A) : cyclicDim f x = (tag x).natDegree := span_dim (ht x).1 x (ht x).2.2
  let e : Z ≃ (Σ h : D, {x : A // HasAnn f h.val x}) := {
    toFun := fun z => ⟨⟨tag z.val, (ht z.val).1, (ht z.val).2.1, (hdim z.val).symm.trans z.2⟩,
      z.val, (ht z.val).2.2⟩
    invFun := fun ⟨h, x⟩ => ⟨x.1, (span_dim h.2.1 x.1 x.2).trans h.2.2.2⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨h, hm, hd, hdeg⟩, ⟨x, hx⟩⟩
      have he : tag x = h := (existsUnique_ann hf x).unique (ht x) ⟨hm, hd, hx⟩
      subst h
      rfl }
  let _ : Finite D := finite_DSet f d
  let _ := Fintype.ofFinite D
  have : Module.Finite K A := hf.finite_adjoinRoot
  have : Finite A := Module.finite_of_finite K
  change Nat.card Z = ∑ᶠ h : D, Nat.card (AdjoinRoot h.val)ˣ
  rw [Nat.card_congr e, Nat.card_sigma, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun h _ => card_hasAnn hf h.2.1 h.2.2.1

/-- An intertwining equivalence identifies the entire forward orbit, not just a basis. -/
private theorem orbit_dim {K L : Type*} [Field K] [Field L] [Algebra K L]
    {f : K[X]} (q : ℕ) (e : AdjoinRoot f ≃ₗ[K] L)
    (he : ∀ z, e (AdjoinRoot.root f * z) = (e z) ^ q) (x : AdjoinRoot f) :
    finrank K (Submodule.span K (Set.range fun i : ℕ => (e x) ^ (q ^ i))) = cyclicDim f x := by
  have hi (i : ℕ) : e (AdjoinRoot.root f ^ i * x) = (e x) ^ (q ^ i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_assoc, he, ih, ← pow_mul, pow_succ q i]
  have hspan : (Submodule.span K (Set.range fun i : ℕ => AdjoinRoot.root f ^ i * x)).map
      e.toLinearMap = Submodule.span K (Set.range fun i : ℕ => (e x) ^ (q ^ i)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    exact congrArg Set.range (funext hi)
  rw [← hspan, LinearEquiv.finrank_map_eq]

private theorem rank_count (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (k : ℕ) (hk : k ≤ finrank K L) :
    let n := finrank K L
    let q := Nat.card K
    Nat.card {a : L // finrank K (Submodule.span K (Set.range fun i : ℕ => a ^ (q ^ i))) + k = n} =
      ∑ᶠ h : {h : K[X] // h.Monic ∧ h ∣ X ^ n - 1 ∧ h.natDegree = n - k},
        Nat.card (AdjoinRoot h.val)ˣ := by
  classical
  let _ := Fintype.ofFinite K
  have : Finite L := Module.finite_of_finite K
  let _ := Fintype.ofFinite L
  let n := finrank K L
  let q := Nat.card K
  let f : K[X] := X ^ n - 1
  have hn : 0 < n := Module.finrank_pos
  have hf : f.Monic := monic_X_pow_sub_one hn.ne'
  obtain ⟨e, he⟩ := exists_frob_equiv K L
  have heq (z : AdjoinRoot f) : e (AdjoinRoot.root f * z) = e z ^ q := by
    simpa only [q, Nat.card_eq_fintype_card] using he z
  let changeBasis : {x : AdjoinRoot f // cyclicDim f x = n - k} ≃
      {a : L // finrank K (Submodule.span K (Set.range fun i : ℕ => a ^ (q ^ i))) + k = n} :=
    e.toEquiv.subtypeEquiv fun x => by
      have hd : finrank K (Submodule.span K
          (Set.range fun i : ℕ => (e.toEquiv x) ^ (q ^ i))) = cyclicDim f x :=
        orbit_dim (f := f) q e heq x
      rw [hd]
      change k ≤ n at hk
      omega
  exact (Nat.card_congr changeBasis.symm).trans (quotient_count hf (n - k))

section Lifts

variable {K : Type*} [Field K]

private theorem unit_mk (f p : K[X]) : IsUnit (AdjoinRoot.mk f p) ↔ IsCoprime p f := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v,hv⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot f)
    have h : f ∣ v * p - 1 := AdjoinRoot.mk_eq_zero.mp (by
      rw [map_sub, map_mul, map_one, hv, ← hu, Units.inv_mul, sub_self])
    obtain ⟨w,hw⟩ := h
    exact ⟨v, -w, by linear_combination hw⟩
  · rintro ⟨v,w,hw⟩
    apply IsUnit.of_mul_eq_one_right (AdjoinRoot.mk f v)
    simpa [map_add, map_mul, AdjoinRoot.mk_self] using congrArg (AdjoinRoot.mk f) hw

private noncomputable def unitsEquiv (R : Type*) [CommRing R] : Rˣ ≃ {x : R // IsUnit x} where
  toFun u := ⟨u,u.isUnit⟩
  invFun y := y.prop.unit
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Splitting off one linear cofactor leaves one freely chosen scalar. -/
private noncomputable def liftEquiv [Finite K] (g : K[X]) (hg : g.Monic) (a : K) :
    AdjoinRoot g × K ≃ AdjoinRoot (g * (X - C a)) := by
  let f := g * (X - C a)
  let rep := AdjoinRoot.modByMonicHom hg
  let F (z : AdjoinRoot g × K) := AdjoinRoot.mk f (rep z.1 + C z.2 * g)
  have hf := hg.mul (monic_X_sub_C a)
  let _ : Module.Finite K (AdjoinRoot g) := hg.finite_adjoinRoot
  let _ : Module.Finite K (AdjoinRoot f) := hf.finite_adjoinRoot
  let _ : Finite (AdjoinRoot f) := Module.finite_of_finite K
  refine Equiv.ofBijective F ((Nat.bijective_iff_injective_and_card F).mpr ⟨?_,?_⟩)
  · rintro ⟨y,c⟩ ⟨z,d⟩ h
    have hv := AdjoinRoot.mk_eq_mk.mp h
    have hx : g ∣ (rep y + C c * g) - (rep z + C d * g) := (dvd_mul_right ..).trans hv
    have he := AdjoinRoot.mk_eq_mk.mpr hx
    simp only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero] at he
    rw [show AdjoinRoot.mk g (rep y) = y from AdjoinRoot.mk_leftInverse hg y,
      show AdjoinRoot.mk g (rep z) = z from AdjoinRoot.mk_leftInverse hg z] at he
    obtain rfl : y = z := he
    change g * (X - C a) ∣ rep y + C c * g - (rep y + C d * g) at hv
    rw [show rep y + C c * g - (rep y + C d * g) = g * (C c - C d) by ring,
      mul_dvd_mul_iff_left hg.ne_zero, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, eval_C] at hv
    rw [sub_eq_zero.mp hv]
  · rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := K) (V := AdjoinRoot g),
      Module.natCard_eq_pow_finrank (K := K) (V := AdjoinRoot f),
      (AdjoinRoot.powerBasis' hg).finrank, (AdjoinRoot.powerBasis' hf).finrank]
    simp [natDegree_mul hg.ne_zero (X_sub_C_ne_zero a), pow_succ]

private theorem lift_unit [Finite K] (g : K[X]) (hg : g.Monic) (a : K) (y : AdjoinRoot g) (c : K) :
    IsUnit (liftEquiv g hg a (y,c)) ↔ IsUnit y ∧
      (AdjoinRoot.modByMonicHom hg y).eval a + c * g.eval a ≠ 0 := by
  let p := AdjoinRoot.modByMonicHom hg y
  change IsUnit (AdjoinRoot.mk (g * (X - C a)) (p + C c * g)) ↔ _
  rw [unit_mk, IsCoprime.mul_right_iff, IsCoprime.add_mul_right_left_iff,
    ← unit_mk g, AdjoinRoot.mk_leftInverse hg y]
  apply and_congr_right; intro _
  rw [isCoprime_comm, (irreducible_X_sub_C a).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot.def]
  simp [p]

open scoped Classical in
private theorem phi_lift [Finite K] (g : K[X]) (hg : g.Monic) (a : K) :
    Nat.card (AdjoinRoot (g * (X - C a)))ˣ = Nat.card (AdjoinRoot g)ˣ *
      (if g.eval a = 0 then Nat.card K else Nat.card K - 1) := by
  classical
  let rep := AdjoinRoot.modByMonicHom hg
  let U := {y : AdjoinRoot g // IsUnit y}
  let T (y : U) := {c : K // (rep y.val).eval a + c * g.eval a ≠ 0}
  let e : (Σ y : U, T y) ≃ {z : AdjoinRoot g × K // IsUnit z.1 ∧
      (rep z.1).eval a + z.2 * g.eval a ≠ 0} := {
    toFun := fun z => ⟨(z.1.val,z.2.val),z.1.prop,z.2.prop⟩
    invFun := fun z => ⟨⟨z.val.1,z.prop.1⟩,⟨z.val.2,z.prop.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let E := e.trans ((liftEquiv g hg a).subtypeEquiv (p := fun z => IsUnit z.1 ∧
      (rep z.1).eval a + z.2*g.eval a ≠ 0) (q := IsUnit) (fun z => (lift_unit g hg a z.1 z.2).symm))
  let _ : Module.Finite K (AdjoinRoot g) := hg.finite_adjoinRoot
  let _ : Finite (AdjoinRoot g) := Module.finite_of_finite K
  let _ := Fintype.ofFinite U
  have hc (y : U) : Nat.card (T y) = if g.eval a = 0 then Nat.card K else Nat.card K - 1 := by
    by_cases h : g.eval a = 0
    · have hcp : IsCoprime (rep y.val) g := (unit_mk g _).mp (by
        rw [AdjoinRoot.mk_leftInverse hg y.val]; exact y.prop)
      obtain ⟨u,v,hu⟩ := hcp
      have hp : (rep y.val).eval a ≠ 0 := by
        intro hz; have he := congrArg (eval a) hu; simp [hz,h] at he
      simp [T,h,hp]
    · let t := -(rep y.val).eval a / g.eval a
      have hiff (c : K) : (rep y.val).eval a + c*g.eval a ≠ 0 ↔ c ≠ t := by
        rw [ne_eq, add_eq_zero_iff_neg_eq, eq_comm (a := -(rep y.val).eval a), ← eq_div_iff h]
      change Nat.card {c : K // _} = _
      rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), ite_eq_right h]
      change (({t} : Set K)ᶜ).ncard = _
      rw [Set.ncard_compl _ (Set.toFinite _), Set.ncard_singleton]
  rw [Nat.card_congr (unitsEquiv _), ← Nat.card_congr E, Nat.card_sigma]
  simp_rw [hc]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
    Nat.card_congr (unitsEquiv (AdjoinRoot g))]; rfl

end Lifts

section Divisors

variable {K : Type*} [Field K]
private noncomputable abbrev F (K : Type*) [Field K] (n : ℕ) : K[X] := X ^ n - 1
private abbrev Roots (K : Type*) [Field K] (n : ℕ) := {a : K // a ^ n = 1}

private theorem root_card [Finite K] {n : ℕ} (hn : 0 < n) :
    Nat.card (Roots K n) = n.gcd (Nat.card K - 1) := by
  classical
  let _ := Fintype.ofFinite K
  let e : Roots K n ≃ {u : Kˣ // u ^ n = 1} := {
    toFun := fun a => ⟨Units.mk0 a.val (by rintro hz; have h := a.prop; simp [hz, hn.ne'] at h),
      Units.ext (by simpa using a.prop)⟩
    invFun := fun u => ⟨(u.val : K), by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val u.prop⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => Subtype.ext (Units.ext rfl) }
  let d := n.gcd (Fintype.card Kˣ)
  have hd : d ≠ 0 := (Nat.gcd_pos_of_pos_left _ hn).ne'
  have he (u : Kˣ) : u^n = 1 ↔ u^d = 1 := by
    simp only [← orderOf_dvd_iff_pow_eq_one, d, Nat.dvd_gcd_iff, orderOf_dvd_card, and_true]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [he]; rw [← sum_card_orderOf_eq_card_pow_eq_one hd]
  calc
    _ = ∑ i ∈ d.divisors, Nat.totient i := by
      apply Finset.sum_congr rfl; intro i hi
      exact IsCyclic.card_orderOf_eq_totient
        ((Nat.dvd_of_mem_divisors hi).trans (Nat.gcd_dvd_right ..))
    _ = _ := by rw [Nat.sum_totient]; dsimp [d]; rw [Fintype.card_units, Nat.card_eq_fintype_card]

private noncomputable abbrev omitted {n : ℕ} (a : Roots K n) := F K n /ₘ (X - C a.val)

private theorem factor {n : ℕ} (a : Roots K n) : omitted a * (X - C a.val) = F K n := by
  rw [mul_comm]; apply mul_divByMonic_eq_iff_isRoot.mpr; simp [IsRoot.def, F, a.prop]

private noncomputable def ofRoot {n : ℕ} (hn : 0 < n) (a : Roots K n) : DSet (F K n) (n-1) := by
  have hf : (F K n).Monic := monic_X_pow_sub_one hn.ne'
  have hg := (monic_X_sub_C a.val).of_mul_monic_right ((factor a).symm ▸ hf)
  refine ⟨omitted a,hg,⟨_,(factor a).symm⟩,?_⟩
  have hd := congrArg natDegree (factor a)
  rw [natDegree_mul hg.ne_zero (X_sub_C_ne_zero _), natDegree_X_sub_C] at hd
  have hdeg : (F K n).natDegree = n := by simpa [F] using natDegree_X_pow_sub_C (n := n) (1 : K)
  omega

private noncomputable def rootEquiv {n : ℕ} (hn : 0 < n) : Roots K n ≃ DSet (F K n) (n-1) := by
  refine Equiv.ofBijective (ofRoot hn) ⟨?_,?_⟩
  · intro a b he
    have hh : omitted a = omitted b := congrArg Subtype.val he
    have hx := (factor a).trans (factor b).symm
    rw [hh] at hx
    have hab := mul_left_cancel₀ (ofRoot hn b).prop.1.ne_zero hx
    apply Subtype.ext
    exact C_injective (sub_right_inj.mp hab)
  · rintro ⟨h,hm,⟨d,hd⟩,hg⟩
    have hf : (F K n).Monic := monic_X_pow_sub_one hn.ne'
    have hmd := hm.of_mul_monic_left (hd ▸ hf)
    have hdeg := congrArg natDegree hd
    have hfdeg : (F K n).natDegree = n := by simpa [F] using natDegree_X_pow_sub_C (n := n) (1 : K)
    rw [hfdeg, natDegree_mul hm.ne_zero hmd.ne_zero, hg] at hdeg
    let a := -d.coeff 0
    have hlin : X - C a = d := by rw [hmd.eq_X_add_C (by omega)]; simp [a]
    have hv : (F K n).eval a = 0 := by rw [hd, ← hlin, eval_mul]; simp
    have ha : a ^ n = 1 := by simpa [F,sub_eq_zero] using hv
    let z : Roots K n := ⟨a,ha⟩
    refine ⟨z, Subtype.ext ?_⟩
    change omitted z = h
    apply mul_right_cancel₀ (X_sub_C_ne_zero a)
    exact (factor z).trans (hd.trans (by rw [hlin]))

private theorem eval_omitted {n : ℕ} (a : Roots K n) : (omitted a).eval a.val =
    (n : K) * a.val ^ (n-1) := by
  have hh := congrArg (fun p : K[X] => eval a.val (derivative p)) (factor a)
  simpa [derivative_mul, derivative_X_pow] using hh

private theorem full_count (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    Nat.card {a : L // finrank K (Submodule.span K (Set.range fun i : ℕ => a ^ (Nat.card K ^ i))) =
      finrank K L} = Nat.card (AdjoinRoot (F K (finrank K L)))ˣ := by
  classical
  let n := finrank K L
  let f := F K n
  have hm : f.Monic := monic_X_pow_sub_one (show n ≠ 0 from Module.finrank_pos.ne')
  have hd : f.natDegree = n := by simpa [f,F] using natDegree_X_pow_sub_C (n := n) (1 : K)
  let _ : Unique (DSet f n) := ⟨⟨⟨f,hm,dvd_refl _,hd⟩⟩,fun h => Subtype.ext
    (eq_of_monic_of_dvd_of_natDegree_le h.prop.1 hm h.prop.2.1 (hd.trans h.prop.2.2.symm).le).symm⟩
  have h := rank_count K L 0 (Nat.zero_le _)
  simp only [Nat.add_zero, Nat.sub_zero] at h
  exact h.trans (show (∑ᶠ g : DSet f n, Nat.card (AdjoinRoot g.val)ˣ) = _ by
    rw [finsum_unique]; rfl)

end Divisors
end FiniteField.OneNormalRatio

namespace FiniteField

open OneNormalRatio _root_.Polynomial Module

/-- **Normal and one-normal elements.** Let $L/K$ be a degree-$n$ extension of a finite field of
order $q$ and characteristic $p$, with $n\ge2$. Let $N_0$ and $N_1$ count the elements whose
Frobenius conjugates span a space over $K$ of dimension $n$ and $n-1$, respectively. Then
$qN_1=\gcd(n,q-1)N_0$ if $p\mid n$, and $(q-1)N_1=\gcd(n,q-1)N_0$ otherwise.

Source: J. J. R. Aguirre and V. G. L. Neumann, *Number of k-normal elements over a finite
field*, [arXiv:2202.09866v1](https://arxiv.org/pdf/2202.09866v1), Theorem 3.1 (2), p. 4,
and Proposition 4.1 (5), pp. 7–8. They give the two product counts and identify the number of
distinct linear factors as $\gcd(n,q-1)$. In Theorem 2.2, pp. 2–3, they attribute the divisor
count to Huczynska, Mullen, Panario and Thomson [3, Theorem 3.5]. Immediately after the proof of
Proposition 4.1 on [p. 8](https://arxiv.org/pdf/2202.09866v1#page=8), Aguirre and Neumann state
$N_1=v_1N_0/q$ when $p\mid n$ and $N_1=v_1N_0/(q-1)$ otherwise, with $v_1=\gcd(n,q-1)$.
Here the denominators are cleared, and the identity is proved by counting unit lifts. -/
public theorem card_oneNormal_mul_eq_normal (K L : Type*) [Field K] [Finite K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (hn : 2 ≤ finrank K L) :
    let n := finrank K L
    let q := Nat.card K
    let d (a : L) := finrank K (Submodule.span K (Set.range fun i : ℕ => a ^ (q ^ i)))
    (if ringChar K ∣ n then q else q-1) * Nat.card {a : L // d a + 1 = n} =
      n.gcd (q-1) * Nat.card {a : L // d a = n} := by
  classical
  let n := finrank K L
  let f := F K n
  let q := Nat.card K
  have hn' : 0 < n := by change 2 ≤ n at hn; omega
  let c := if ringChar K ∣ n then q else q-1
  have h₁ := rank_count K L 1 (by omega)
  dsimp only at h₁ ⊢
  rw [h₁, full_count]
  let _ : Finite (DSet f (n-1)) := finite_DSet ..
  let _ := Fintype.ofFinite (DSet f (n-1))
  let _ := Fintype.ofFinite (Roots K n)
  change c * (∑ᶠ h : DSet f (n-1), Nat.card (AdjoinRoot h.val)ˣ) =
    n.gcd (q-1) * Nat.card (AdjoinRoot f)ˣ
  rw [finsum_eq_sum_of_fintype, ← (rootEquiv (K := K) hn').sum_comp, Finset.mul_sum]
  have term (a : Roots K n) : c * Nat.card (AdjoinRoot ((rootEquiv hn') a).val)ˣ =
      Nat.card (AdjoinRoot f)ˣ := by
    have ha : a.val ≠ 0 := by intro hz; have h := a.prop; simp [hz,hn'.ne'] at h
    have hh := phi_lift (omitted a) (ofRoot hn' a).prop.1 a.val
    rw [OneNormalRatio.factor, eval_omitted, mul_eq_zero,
      CharP.cast_eq_zero_iff K (ringChar K)] at hh
    change c * Nat.card (AdjoinRoot (omitted a))ˣ = Nat.card (AdjoinRoot f)ˣ
    simpa [c, f, q, ha, mul_comm] using hh.symm
  simp_rw [term]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
    root_card hn']; rfl

end FiniteField
