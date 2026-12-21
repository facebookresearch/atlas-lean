/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.FractionalIdeal.GroupAction
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Tactic

/-!
# A cyclic norm-one criterion for fractional ideals

The product of all the translates of an integral ideal is the extension of its relative
norm: above one prime the multiplicity in this product is the stabilizer order. For a
fractional ideal with translate product one, summing the partial products produces a
nonzero ideal whose translate ratio is the original fractional ideal. This sum cannot
cancel, even when the ideal class is nonprincipal.
-/

noncomputable section
namespace MathlibExt.NumberTheory
open NumberField IsDedekindDomain Ideal UniqueFactorizationMonoid
open scoped Pointwise FractionalIdealUnits nonZeroDivisors

private lemma orbitProduct {G X M : Type*} [Group G] [Fintype G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] [CommMonoid M] (x : X) (f : X → M)
    (e : ℕ) (he : Fintype.card X * e = Fintype.card G) :
    (∏ g : G, f (g • x)) = ∏ y : X, f y ^ e := by
  classical
  let F (y : X) := {g : G // g • x=y}
  have same (y : X) : Fintype.card (F y) = Fintype.card (F x) := by
    obtain ⟨h,hh⟩ := MulAction.exists_smul_eq G x y
    let a : F x ≃ F y := {
      toFun := fun g ↦ ⟨h*g.1,by rw [mul_smul,g.2,hh]⟩
      invFun := fun g ↦ ⟨h⁻¹*g.1,by rw [mul_smul,g.2,←hh,inv_smul_smul]⟩
      left_inv := fun _ ↦ Subtype.ext (inv_mul_cancel_left ..)
      right_inv := fun _ ↦ Subtype.ext (mul_inv_cancel_left ..)}
    exact (Fintype.card_congr a).symm
  let E := Equiv.sigmaFiberEquiv (fun g : G ↦ g • x)
  have c := Fintype.card_congr E
  change Fintype.card (Σ y, F y) = _ at c; rw [Fintype.card_sigma] at c
  simp_rw [same] at c; simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at c
  have hpos : 0<Fintype.card X := @Fintype.card_pos _ _ ⟨x⟩
  have n := Nat.eq_of_mul_eq_mul_left hpos (c.trans he.symm)
  rw [← E.prod_comp, Fintype.prod_sigma]; apply Finset.prod_congr rfl; intro y _
  change (∏ g : F y, f (g.1 • x)) = _
  simp_rw [fun g : F y ↦ g.property]; simp [same,n]

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
private abbrev A := 𝓞 K
private abbrev B := 𝓞 L
private abbrev G := Gal(L/K)
private abbrev FI := FractionalIdeal (𝓞 L)⁰ L
set_option maxHeartbeats 900000 in
-- Transferring the norm formula through both integer rings elaborates several scalar towers.
private lemma idealProd (I : Ideal (B L)) (hI : I ≠ 0) :
    (∏ σ : G K L, σ • I) = (Ideal.relNorm (A K) I).map (algebraMap (A K) (B L)) := by
  classical
  have primeCase (P : Ideal (B L)) (nz : P≠0) (prime : P.IsPrime) :
      (∏ σ : G K L, σ • P) = (Ideal.relNorm (A K) P).map (algebraMap (A K) (B L)) := by
    let p := P.under (A K)
    have p0 : p ≠ 0 := Ideal.under_ne_bot (A K) nz
    have mp := Ring.DimensionLEOne.maximalOfPrime nz prime
    have mp' : p.IsMaximal := Ideal.IsMaximal.under (A K) P
    let T := p.primesOver (B L)
    let ft := Fintype.ofFinite T
    have pPrime : p.IsPrime := mp'.isPrime
    let act : MulAction (G K L) T := Ideal.instMulActionElemPrimesOver
    have transitive : MulAction.IsPretransitive (G K L) T :=
      Ideal.isPretransitive_of_isGaloisGroup (B := B L) p (G K L)
    let e := p.ramificationIdxIn (B L); let f := p.inertiaDegIn (B L)
    have iden := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (B L) (G K L)
    have card : Fintype.card T*(e*f)=Fintype.card (G K L) := by
      simpa only [Nat.card_eq_fintype_card,Set.ncard_eq_toFinset_card',Set.toFinset_card] using iden
    let x : T := ⟨P,prime,inferInstance⟩
    have orb := orbitProduct (G := G K L) x (fun y : T ↦ y.1) (e*f) card
    change (∏ σ : G K L, σ • P) = _ at orb
    rw [orb,Ideal.relNorm_eq_pow_of_isMaximal P p,Ideal.map_pow,
      Ideal.map_algebraMap_eq_finsetProd_pow p0,← Finset.prod_set_coe,← Finset.prod_pow]
    apply Finset.prod_congr rfl; intro y _
    have := y.2.1; have := y.2.2
    rw [←pow_mul,←Ideal.ramificationIdxIn_eq_ramificationIdx p y.1 (G K L),
      ←Ideal.inertiaDegIn_eq_inertiaDeg p P (G K L)]
  rw [←prod_normalizedFactors_eq_self hI]
  refine Multiset.prod_induction (fun J : Ideal (B L) ↦ (∏ σ : G K L, σ • J) =
    (Ideal.relNorm (A K) J).map (algebraMap (A K) (B L))) _ ?_ ?_ ?_
  · intro a b ha hb; simp_rw [smul_mul',Finset.prod_mul_distrib,map_mul,Ideal.map_mul,ha,hb]
  · have H (σ : G K L) : σ • (1 : Ideal (B L)) = 1 := by
      rw [Ideal.pointwise_smul_def, Ideal.one_eq_top, Ideal.map_top]
    calc
      _ = 1 := Finset.prod_eq_one (fun σ _ ↦ H σ)
      _ = _ := by
        rw [map_one]; simp only [Ideal.one_eq_top, Ideal.map_top]
  · intro P hp; exact primeCase P (ne_zero_of_mem_normalizedFactors hp)
      ((Ideal.mem_normalizedFactors_iff hI).mp hp).1

private lemma equivGen {G : Type*} [Group G] [Finite G] (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) : ∃ e : Fin (orderOf g) ≃ G, ∀ j, e j=g^(j:ℕ) := by
  let E := finEquivZPowers (isOfFinOrder_of_finite g)
  let F : Subgroup.zpowers g ≃ G := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective,fun x ↦ ⟨⟨x,hg x⟩,rfl⟩⟩
  exact ⟨E.trans F,fun _ ↦ rfl⟩

omit [IsGalois K L] in
private lemma cob (σ : G K L) (hg : ∀ τ, τ ∈ Subgroup.zpowers σ) (I : (FI L)ˣ) :
    (∏ τ : G K L, τ • I) = 1 ↔ ∃ J : (FI L)ˣ, I = (σ • J)/J := by
  classical
  let n := orderOf σ; have hn : n≠0 := (isOfFinOrder_of_finite σ).orderOf_pos.ne'
  obtain ⟨e,he⟩ := equivGen σ hg
  constructor
  · intro h
    let p (j : ℕ) : FI L := ∏ k ∈ Finset.range j, (σ^k) • (I:FI L)
    have pn : p n=1 := by
      rw [←e.prod_comp] at h
      have H : (∏ j : Fin n, (σ ^ (j:ℕ)) • (I:FI L)) = 1 := by
        simpa only [he,Units.coe_prod,FractionalIdeal.units_smul_val,Units.val_one] using
          congrArg Units.val h
      exact (Fin.prod_univ_eq_prod_range (fun k ↦ (σ^k) • (I:FI L)) n).symm.trans H
    let J := ∑ j ∈ Finset.range n, p j
    have onele : (1:FI L) ≤ J := by
      have h0 : p 0=1 := by simp [p]
      rw [←h0]; exact Finset.single_le_sum (f := p) (fun i _ ↦ FractionalIdeal.zero_le _)
        (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))
    have jnz : J≠0 := fun h ↦ one_ne_zero (le_antisymm (h ▸ onele) (FractionalIdeal.zero_le _))
    have step (j : ℕ) : (I:FI L)*(σ • p j)=p (j+1) := by
      dsimp only [p]; rw [Finset.prod_range_succ' (fun k ↦ σ^k • (I:FI L)) j]
      simp only [Finset.smul_prod',smul_smul,pow_succ',
        pow_zero,one_smul,mul_comm]
    have invariant : (I:FI L)*(σ • J)=J := by
      change _*(σ • ∑ j ∈ Finset.range n, p j)=_
      rw [Finset.smul_sum,Finset.mul_sum]; simp_rw [step]
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
      change ∑ j ∈ Finset.range n, p (j+1) = ∑ j ∈ Finset.range n, p j
      rw [hm,Finset.sum_range_succ,Finset.sum_range_succ' p,
        show p (m+1)=1 by simpa only [hm] using pn,
        show p 0=1 by simp [p]]
    let u := Units.mk0 J jnz
    have hu : I*(σ • u)=u := Units.ext invariant
    refine ⟨u⁻¹,?_⟩
    rw [smul_inv',div_inv_eq_mul,← mul_div_cancel_right I (σ • u),hu,div_eq_mul_inv]; ac_rfl
  · rintro ⟨J,rfl⟩; simp_rw [smul_div',smul_smul,Finset.prod_div_distrib]
    have H := Fintype.prod_equiv (Equiv.mulRight σ) (fun τ : G K L ↦ (τ*σ) • J)
      (fun τ ↦ τ • J) (fun _ ↦ rfl)
    rw [show (∏ τ : G K L, (τ*σ) • J)=_ from H,div_self']

/-- **In a cyclic extension, an ideal of relative norm one is a Galois coboundary.**
Let $L/K$ be a Galois extension of number fields whose Galois group is cyclic, and fix a
generator $\sigma$ of $\mathrm{Gal}(L/K)$. A nonzero fractional ideal $I$ of $\mathcal O_L$ has
relative norm one, in the sense that there are integral ideals $a,b$ with $b\ne0$, $Ib=a$ and
$N(a)=N(b)$, if and only if $I=\sigma(J)/J$ for some nonzero fractional ideal $J$ of
$\mathcal O_L$. The ideal $I$ is not assumed to be principal.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, bonus lecture 24,
Lemma 24.9, p. 5, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes24.pdf>. -/
public theorem cyclic_fractional_ideal_norm_one_iff_galois_coboundary (σ : Gal(L/K))
    (hg : ∀ τ, τ ∈ Subgroup.zpowers σ) (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    (∃ a b : Ideal (𝓞 L), b ≠ 0 ∧ (I : FractionalIdeal (𝓞 L)⁰ L) * b = a ∧
      Ideal.relNorm (𝓞 K) a = Ideal.relNorm (𝓞 K) b) ↔
      ∃ J : (FractionalIdeal (𝓞 L)⁰ L)ˣ, I = (σ • J) / J := by
  classical
  rw [←cob K L σ hg I]
  have eqN (a b : Ideal (B L)) (h : (I:FI L)*b=a) (hb : b≠0) :
      Ideal.relNorm (A K) a=Ideal.relNorm (A K) b ↔ (∏ τ : G K L, τ • I)=1 := by
    have b0 : (b:FI L)≠0 := FractionalIdeal.coeIdeal_ne_zero.mpr hb
    have a0 : a≠0 := fun H ↦ mul_ne_zero I.ne_zero b0 (h.trans (H ▸ FractionalIdeal.coeIdeal_bot))
    have prodcoe (a : Ideal (B L)) : (∏ τ : G K L, ((τ • a : Ideal (B L)) : FI L)) =
        ((∏ τ : G K L, τ • a : Ideal (B L)) : FI L) :=
      (map_prod (FractionalIdeal.coeIdealHom (B L)⁰ L) _ _).symm
    have hold : (∏ τ : G K L, τ • ((I:FI L)*(b:FI L))) = ∏ τ : G K L, τ • (a:FI L) :=
      congrArg (fun x : FI L ↦ ∏ τ : G K L, τ • x) h
    simp only [smul_mul',FractionalIdeal.smul_coeIdeal,Finset.prod_mul_distrib,
      prodcoe,idealProd K L a a0,idealProd K L b hb] at hold
    have nz : (∏ τ : G K L, τ • (b:FI L))≠0 := Finset.prod_ne_zero_iff.mpr
      (fun τ _ ↦ (smul_ne_zero_iff_ne τ).mpr b0)
    have nz' :
        ((Ideal.map (algebraMap (A K) (B L)) (Ideal.relNorm (A K) b) : Ideal (B L)):FI L)≠0 := by
      rw [←idealProd K L b hb]; simpa only [FractionalIdeal.smul_coeIdeal,prodcoe] using nz
    constructor
    · intro H; apply Units.ext; rw [Units.coe_prod]
      simp only [FractionalIdeal.units_smul_val,Units.val_one]
      rw [H] at hold; exact (mul_right_cancel₀ nz' (hold.trans (one_mul _).symm))
    · intro H; have hv := congrArg Units.val H
      simp only [Units.coe_prod,FractionalIdeal.units_smul_val,Units.val_one] at hv
      rw [hv,one_mul] at hold; apply Ideal.map_injective_of_faithfullyFlat (A := A K) (B := B L)
      exact FractionalIdeal.coeIdeal_injective hold.symm
  constructor
  · rintro ⟨a,b,hb,h,hN⟩; exact (eqN a b h hb).mp hN
  · intro h; let a := (I:FI L).num; let b := Ideal.span {((I:FI L).den : B L)}
    have hb : b≠0 := Ideal.span_singleton_eq_bot.not.mpr (nonZeroDivisors.ne_zero (I:FI L).den.2)
    have hab : (I:FI L)*b=a := by
      change (I:FI L) * ((Ideal.span {((I:FI L).den : B L)} : Ideal (B L)) : FI L) = _
      rw [mul_comm,FractionalIdeal.coeIdeal_span_singleton]
      exact FractionalIdeal.den_mul_self_eq_num' (B L)⁰ L (I:FI L)
    exact ⟨a,b,hb,hab,(eqN a b hab hb).mpr h⟩

end MathlibExt.NumberTheory
end
