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
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import MathlibExt.FieldTheory.FiniteFieldNormalBasis

/-!
# Counting k-normal elements of finite fields

A normal basis identifies Frobenius with multiplication by `X` modulo `X ^ n - 1`.
The orbit span of a residue of monic annihilator `h` has dimension `h.natDegree`, and
multiplying by the complementary factor identifies the units modulo `h` with precisely
those residues. These facts hold even when the modulus has repeated factors.
-/

namespace FiniteField.KNormalCount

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

end FiniteField.KNormalCount

namespace FiniteField

open KNormalCount _root_.Polynomial Module

/-- **Counting elements by the codimension of their Frobenius span.** In an extension of degree
$n$ of a field of order $q$, an element $a$ is called $k$-normal if the span of its Frobenius
conjugates $a,a^q,a^{q^2},\ldots$ over the base field has dimension $n-k$. For $0\le k\le n$,
the number of such elements is

$$\sum_{\substack{h\mid X^n-1\\h\text{ monic},\ \deg h=n-k}}\Phi_q(h),$$

where $\Phi_q(h)$ is the number of units of $\mathbb F_q[X]/(h)$. Each monic divisor in
the base polynomial ring is counted once; $X^n-1$ need not be square-free. At $k=n$ the
only element is zero and the only divisor is $1$.

Source: J. J. R. Aguirre and V. G. L. Neumann, *Number of k-normal elements over a finite
field*, [arXiv:2202.09866v1](https://arxiv.org/pdf/2202.09866v1), Definition 1.1, p. 1,
Definition 2.1, p. 2, and Theorem 2.2, pp. 2–3. They give the quotient-unit definition and
attribute the divisor sum to Huczynska, Mullen, Panario and Thomson [3, Theorem 3.5], using
a result of Ore [7]. Their Definition 1.1 uses a polynomial gcd and takes $k<n$. The
Frobenius-span formulation is proved here, including the endpoint $k=n$. -/
public theorem natCard_kNormal (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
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

end FiniteField
