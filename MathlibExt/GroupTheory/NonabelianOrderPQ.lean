/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.FinCases


/-!
# Nonabelian groups of order `p * q`

For primes `p < q` with `p ∣ q - 1`, nonabelian groups of order `p * q` exist and are
unique up to isomorphism. They are semidirect products of cyclic groups of orders `q` and `p`
with nontrivial action, and have the stated presentation for every unit of order `p` in `ZMod q`.

The proof uses Sylow's theorems and Schur–Zassenhaus for the decomposition, cyclic automorphism
groups for uniqueness, and complementary cyclic subgroups to establish the presentation's order.
The private helpers are
`MathlibExt.GroupTheory.NonabelianOrderPQWanted.sylow_card`,
`MathlibExt.GroupTheory.NonabelianOrderPQWanted.action_not_commutative`,
`MathlibExt.GroupTheory.NonabelianOrderPQWanted.decomposition`,
`MathlibExt.GroupTheory.NonabelianOrderPQWanted.existence`,
`MathlibExt.GroupTheory.NonabelianOrderPQWanted.prime_card_injective`,
`MathlibExt.GroupTheory.NonabelianOrderPQWanted.semidirect_unique`,
`MathlibExt.GroupTheory.NonabelianOrderPQWanted.uniqueness`, and
`MathlibExt.GroupTheory.NonabelianOrderPQWanted.presentation_card`.

## Main results

* `MathlibExt.GroupTheory.NonabelianOrderPQWanted.nonabelian_order_pq_classification`:
  existence, uniqueness, cyclic semidirect decomposition, and the presentation for every unit
  of order `p`, for primes `p < q` with `p ∣ q - 1`.

## References

J. S. Milne, Group Theory, version 4.01 (2025), Example 5.14, p. 82 (using
Summary 3.5, p. 45, and Lemma 3.19, p. 50); p. 13 for the notation `C_n`,
https://www.jmilne.org/math/CourseNotes/GT.pdf.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.NonabelianOrderPQWanted

private theorem sylow_card {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s)
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = r * s)
    [Fact r.Prime] (P : Sylow r G) : Nat.card P = r := by
  rw [P.card_eq_multiplicity, hG, Nat.factorization_mul hr.ne_zero hs.ne_zero,
    hr.factorization, hs.factorization]
  simp [hne]

private theorem action_not_commutative {N K : Type*} [Group N] [Group K]
    (θ : K →* MulAut N) (hθ : θ ≠ 1) : ¬ IsMulCommutative (N ⋊[θ] K) := by
  intro hc
  apply hθ
  ext k n
  apply SemidirectProduct.inl_injective (φ := θ)
  rw [SemidirectProduct.inl_aut]
  simp only [MonoidHom.one_apply, MulAut.one_apply, map_inv]
  rw [hc.is_comm.comm (SemidirectProduct.inr k) (SemidirectProduct.inl n), mul_assoc,
    mul_inv_cancel, mul_one]

private theorem decomposition {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (G : Type*) [Group G] [Finite G] (hG : Nat.card G = p * q)
    (hna : ¬ IsMulCommutative G) :
    ∃ (Cq Cp : Type*) (_ : Group Cq) (_ : Group Cp) (_ : Fintype Cq) (_ : Fintype Cp)
      (_ : IsCyclic Cq) (_ : IsCyclic Cp), Nat.card Cq = q ∧ Nat.card Cp = p ∧
      ∃ (θ : Cp →* MulAut Cq), θ ≠ 1 ∧ Nonempty (G ≃* (Cq ⋊[θ] Cp)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let P : Sylow q G := Classical.arbitrary _
  have hP : Nat.card P = q := sylow_card hq hp (Nat.ne_of_gt hlt) (hG.trans (Nat.mul_comm p q)) P
  have hidx : P.toSubgroup.index = p := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    simpa only [hP, hG, Nat.mul_comm] using P.toSubgroup.card_mul_index
  have hnum : Nat.card (Sylow q G) = 1 := by
    apply (card_sylow_modEq_one q G).eq_of_lt_of_lt
    · exact (Nat.le_of_dvd hp.pos (hidx ▸ P.card_dvd_index)).trans_lt hlt
    · exact hq.one_lt
  let : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.mp hnum).1
  let : P.toSubgroup.Normal := P.normal_of_subsingleton
  obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime
    (N := P.toSubgroup) (by
      rw [hP, hidx]
      exact (hq.coprime_iff_not_dvd).mpr
        (fun h => (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hp.pos h)))
  have hcardK : Nat.card K = p := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    simpa only [hP, hG, Nat.mul_comm] using hK.card_mul_card
  let : Fintype P.toSubgroup := Fintype.ofFinite _
  let : Fintype K := Fintype.ofFinite _
  let : IsCyclic P.toSubgroup := isCyclic_of_prime_card hP
  let : IsCyclic K := isCyclic_of_prime_card hcardK
  let θ := P.toSubgroup.normalizerMonoidHom.comp
    (Subgroup.inclusion (P.toSubgroup.normalizer_eq_top ▸ (le_top : K ≤ ⊤)))
  let e : (P.toSubgroup ⋊[θ] K) ≃* G := SemidirectProduct.mulEquivSubgroup hK
  let Cq := ULift (Multiplicative (ZMod q))
  let Cp := ULift (Multiplicative (ZMod p))
  have hCq : Nat.card Cq = q := by rw [Nat.card_ulift]; exact Nat.card_zmod q
  have hCp : Nat.card Cp = p := by rw [Nat.card_ulift]; exact Nat.card_zmod p
  let : IsCyclic Cq := isCyclic_of_prime_card hCq
  let : IsCyclic Cp := isCyclic_of_prime_card hCp
  let fN : P.toSubgroup ≃* Cq := mulEquivOfCyclicCardEq (hP.trans hCq.symm)
  let fK : K ≃* Cp := mulEquivOfCyclicCardEq (hcardK.trans hCp.symm)
  let θ' := (MulAut.congr fN).toMonoidHom.comp (θ.comp fK.symm.toMonoidHom)
  let e' : G ≃* (Cq ⋊[θ'] Cp) := e.symm.trans (SemidirectProduct.congr' fN fK)
  refine ⟨Cq, Cp, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hCq, hCp, θ', ?_, ⟨e'⟩⟩
  intro hθ
  let : CommGroup Cq := IsCyclic.commGroup
  let : CommGroup Cp := IsCyclic.commGroup
  apply hna
  rw [hθ] at e'
  exact (e'.trans SemidirectProduct.mulEquivProd).isMulCommutative.mpr inferInstance

private theorem existence {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hdvd : p ∣ q - 1) :
    ∃ (G : Type*) (_ : Group G) (_ : Fintype G),
      Nat.card G = p * q ∧ ¬ IsMulCommutative G := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let N := Multiplicative (ZMod q)
  have hN : Nat.card N = q := Nat.card_zmod q
  let : IsCyclic N := isCyclic_of_prime_card hN
  let : Fintype (MulAut N) := Fintype.ofFinite _
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card (G := MulAut N) p (by
    rw [← Nat.card_eq_fintype_card, IsCyclic.card_mulAut, hN, Nat.totient_prime hq]
    exact hdvd)
  let K := Subgroup.zpowers a
  let θ : K →* MulAut N := K.subtype
  have hθ : θ ≠ 1 := by
    intro h
    have he := DFunLike.congr_fun h (⟨a, Subgroup.mem_zpowers a⟩ : K)
    change a = 1 at he
    have : p = 1 := ha.symm.trans (he ▸ orderOf_one)
    exact hp.ne_one this
  let : Fintype K := Fintype.ofFinite _
  let : Fintype (N ⋊[θ] K) := Fintype.ofEquiv (N × K) SemidirectProduct.equivProd.symm
  refine ⟨ULift (N ⋊[θ] K), inferInstance, inferInstance, ?_, ?_⟩
  · rw [Nat.card_ulift, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hN,
      Nat.card_zpowers, ha, Nat.mul_comm]
  · exact fun hc => action_not_commutative θ hθ
      ((MulEquiv.ulift : ULift (N ⋊[θ] K) ≃* (N ⋊[θ] K)).isMulCommutative.mp hc)

private theorem prime_card_injective {p : ℕ} (hp : p.Prime) {K H : Type*}
    [Group K] [Group H] (hK : Nat.card K = p) (f : K →* H) (hf : f ≠ 1) :
    Function.Injective f := by
  let : Fact p.Prime := ⟨hp⟩
  let : IsSimpleGroup K := isSimpleGroup_of_prime_card hK
  apply f.ker_eq_bot_iff.mp
  rcases ((isSimpleGroup_iff K).mp inferInstance).2 f.ker with hk | hk
  · exact hk
  · exfalso
    apply hf
    ext x
    have hx : x ∈ f.ker := hk ▸ Subgroup.mem_top x
    exact hx

private theorem semidirect_unique {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {N₁ K₁ N₂ K₂ : Type*} [Group N₁] [Group K₁] [Group N₂] [Group K₂]
    [Finite N₁] [Finite N₂] [IsCyclic N₁] [IsCyclic N₂]
    (hN₁ : Nat.card N₁ = q) (hK₁ : Nat.card K₁ = p)
    (hN₂ : Nat.card N₂ = q) (hK₂ : Nat.card K₂ = p)
    (θ₁ : K₁ →* MulAut N₁) (θ₂ : K₂ →* MulAut N₂) (hθ₁ : θ₁ ≠ 1) (hθ₂ : θ₂ ≠ 1) :
    Nonempty ((N₁ ⋊[θ₁] K₁) ≃* (N₂ ⋊[θ₂] K₂)) := by
  classical
  let α : N₁ ≃* N₂ := mulEquivOfCyclicCardEq (hN₁.trans hN₂.symm)
  let ψ : K₁ →* MulAut N₂ := (MulAut.congr α).toMonoidHom.comp θ₁
  have hψ : ψ ≠ 1 := by
    intro h
    apply hθ₁
    apply MonoidHom.ext
    intro k
    apply (MulAut.congr α).injective
    simpa only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.one_apply,
      map_one] using DFunLike.congr_fun h k
  have hi₁ := prime_card_injective hp hK₁ ψ hψ
  have hi₂ := prime_card_injective hp hK₂ θ₂ hθ₂
  let : Fact (Nat.card N₂).Prime := ⟨hN₂ ▸ hq⟩
  let : IsCyclic (MulAut N₂) := (IsCyclic.mulAutMulEquiv N₂).isCyclic.mpr inferInstance
  let : Finite K₁ := Nat.finite_of_card_ne_zero (hK₁ ▸ hp.ne_zero)
  let : Finite K₂ := Nat.finite_of_card_ne_zero (hK₂ ▸ hp.ne_zero)
  have hr : ψ.range = θ₂.range := IsCyclic.subgroup_eq_iff_card_eq.mpr
    (((Nat.card_congr (MonoidHom.ofInjective hi₁).toEquiv).symm.trans hK₁).trans
      ((Nat.card_congr (MonoidHom.ofInjective hi₂).toEquiv).symm.trans hK₂).symm)
  let β : K₁ ≃* K₂ := (MonoidHom.ofInjective hi₁).trans
    ((MulEquiv.subgroupCongr hr).trans (MonoidHom.ofInjective hi₂).symm)
  refine ⟨SemidirectProduct.congr α β fun k => ?_⟩
  have hb : θ₂ (β k) = ψ k := by
    dsimp only [β, MulEquiv.trans_apply]
    rw [MonoidHom.apply_ofInjective_symm, MulEquiv.subgroupCongr_apply,
      MonoidHom.ofInjective_apply]
  apply MulEquiv.ext
  intro n
  have hn := DFunLike.congr_fun hb (α n)
  simpa [ψ, MulAut.congr] using hn.symm

private theorem presentation_card {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (i : (ZMod q)ˣ) (hi : orderOf i = p) :
    let R : Set (FreeGroup (Fin 2)) :=
      {FreeGroup.of (0 : Fin 2) ^ p, FreeGroup.of (1 : Fin 2) ^ q,
        FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) *
          (FreeGroup.of (0 : Fin 2))⁻¹ *
          ((FreeGroup.of (1 : Fin 2)) ^ (i : ZMod q).val)⁻¹}
    ∃ (_ : Fintype (PresentedGroup R)),
      Nat.card (PresentedGroup R) = p * q ∧ ¬ IsMulCommutative (PresentedGroup R) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  intro R
  let N₀ := Multiplicative (ZMod q)
  let K₀ := Subgroup.zpowers i
  let c : K₀ := ⟨i, Subgroup.mem_zpowers i⟩
  let d : N₀ := Multiplicative.ofAdd 1
  let θ : K₀ →* MulAut N₀ := (MulAutMultiplicative (ZMod q)).symm.toMonoidHom.comp
    (AddAut.mulLeft.comp K₀.subtype)
  let S := N₀ ⋊[θ] K₀
  let a₀ : S := SemidirectProduct.inr c
  let b₀ : S := SemidirectProduct.inl d
  have hic : i ≠ 1 := fun h => hp.ne_one (hi.symm.trans (h ▸ orderOf_one))
  have hdpow : d ^ q = 1 := by
    change Multiplicative.ofAdd (q • (1 : ZMod q)) = Multiplicative.ofAdd 0
    congr 1
    simp
  have hcpow : c ^ p = 1 := by
    apply Subtype.ext
    exact hi ▸ pow_orderOf_eq_one i
  have ha₀ : a₀ ^ p = 1 := by rw [← map_pow, hcpow, map_one]
  have hb₀ : b₀ ^ q = 1 := by rw [← map_pow, hdpow, map_one]
  have hθd : θ c d = d ^ (i : ZMod q).val := by
    change Multiplicative.ofAdd ((i : ZMod q) * 1) =
      Multiplicative.ofAdd ((i : ZMod q).val • (1 : ZMod q))
    simp
  have hab₀ : a₀ * b₀ * a₀⁻¹ = b₀ ^ (i : ZMod q).val := by
    rw [← map_inv, ← SemidirectProduct.inl_aut, hθd, map_pow]
  let t : Fin 2 → S := fun j => if j = 0 then a₀ else b₀
  have ht : ∀ r ∈ R, FreeGroup.lift t r = 1 := by
    intro r hr
    simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · simpa [t] using ha₀
    · simpa [t] using hb₀
    · simp [t, hab₀]
  let f : PresentedGroup R →* S := PresentedGroup.toGroup ht
  let a : PresentedGroup R := PresentedGroup.of (0 : Fin 2)
  let b : PresentedGroup R := PresentedGroup.of (1 : Fin 2)
  have hfa : f a = a₀ := by simp [f, a, t]
  have hfb : f b = b₀ := by simp [f, b, t]
  have hap : a ^ p = 1 := by
    simpa only [a, b, PresentedGroup.of, map_pow] using (PresentedGroup.one_of_mem (rels := R)
      (x := FreeGroup.of (0 : Fin 2) ^ p) (by simp [R]))
  have hbq : b ^ q = 1 := by
    simpa only [a, b, PresentedGroup.of, map_pow] using (PresentedGroup.one_of_mem (rels := R)
      (x := FreeGroup.of (1 : Fin 2) ^ q) (by simp [R]))
  have hab : a * b * a⁻¹ = b ^ (i : ZMod q).val := by
    apply mul_inv_eq_one.mp
    simpa only [a, b, PresentedGroup.of, map_mul, map_inv, map_pow] using
      (PresentedGroup.one_of_mem (rels := R)
      (x := FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) *
        (FreeGroup.of (0 : Fin 2))⁻¹ * ((FreeGroup.of (1 : Fin 2)) ^ (i : ZMod q).val)⁻¹)
      (by simp [R]))
  have hane : a ≠ 1 := by
    intro h
    have he : a₀ = 1 := hfa.symm.trans (h ▸ map_one f)
    have hec : c = 1 := SemidirectProduct.inr_injective he
    have hei : i = 1 := congrArg Subtype.val hec
    exact hic hei
  have hbne : b ≠ 1 := by
    intro h
    have he : b₀ = 1 := hfb.symm.trans (h ▸ map_one f)
    have hed : d = 1 := SemidirectProduct.inl_injective he
    exact one_ne_zero (congrArg (Multiplicative.toAdd : N₀ → ZMod q) hed)
  have hoa : orderOf a = p := orderOf_eq_prime hap hane
  have hob : orderOf b = q := orderOf_eq_prime hbq hbne
  let N := Subgroup.zpowers b
  let K := Subgroup.zpowers a
  let : Finite N := (isOfFinOrder_iff_pow_eq_one.mpr ⟨q, hq.pos, hbq⟩).finite_zpowers
  let : Finite K := (isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, hap⟩).finite_zpowers
  have hN : Nat.card N = q := (Nat.card_zpowers b).trans hob
  have hK : Nat.card K = p := (Nat.card_zpowers a).trans hoa
  have han : a ∈ Subgroup.normalizer (N : Set (PresentedGroup R)) := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    apply Subgroup.eq_of_le_of_card_ge
    · rw [MonoidHom.map_zpowers]
      apply Subgroup.zpowers_le.mpr
      change a * b * a⁻¹ ∈ N
      rw [hab]
      exact N.pow_mem (Subgroup.mem_zpowers b) _
    · exact (Nat.card_congr (N.equivMapOfInjective (MulAut.conj a).toMonoidHom
        (MulAut.conj a).injective).toEquiv).le
  let : N.Normal := Subgroup.normalizer_eq_top_iff.mp (by
    apply (Subgroup.eq_top_iff' _).mpr
    apply PresentedGroup.generated_by R
    intro j
    fin_cases j
    · exact han
    · exact Subgroup.le_normalizer (Subgroup.mem_zpowers b))
  have hsup : N ⊔ K = ⊤ := by
    apply (Subgroup.eq_top_iff' _).mpr
    apply PresentedGroup.generated_by R
    intro j
    fin_cases j
    · exact (le_sup_right : K ≤ N ⊔ K) (Subgroup.mem_zpowers a)
    · exact (le_sup_left : N ≤ N ⊔ K) (Subgroup.mem_zpowers b)
  have hdis : Disjoint N K := Subgroup.disjoint_of_coprime_natCard (by
    rw [hN, hK]
    exact (hq.coprime_iff_not_dvd).mpr
      (fun h => (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hp.pos h)))
  have hcompl : N.IsComplement' K := Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdis (by
    rw [← Subgroup.normal_mul, hsup]
    rfl)
  let : Fintype N := Fintype.ofFinite _
  let : Fintype K := Fintype.ofFinite _
  let : Fintype (PresentedGroup R) := Fintype.ofEquiv (N × K) (Equiv.ofBijective _ hcompl)
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [← hcompl.card_mul_card, hN, hK, Nat.mul_comm]
  · intro hc
    have he := congrArg f (hc.is_comm.comm a b)
    rw [map_mul, map_mul, hfa, hfb] at he
    have hl := congrArg SemidirectProduct.left he
    change (1 : N₀) * θ c d = d * θ 1 1 at hl
    simp only [one_mul, map_one, mul_one] at hl
    have hei : (i : ZMod q) = 1 := by
      have hz := congrArg (Multiplicative.toAdd : N₀ → ZMod q) hl
      change (i : ZMod q) * 1 = 1 at hz
      simpa only [mul_one] using hz
    exact hic (Units.ext hei)

private theorem uniqueness {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (G H : Type*) [Group G] [Group H] [Finite G] [Finite H]
    (hG : Nat.card G = p * q) (hH : Nat.card H = p * q)
    (hnaG : ¬ IsMulCommutative G) (hnaH : ¬ IsMulCommutative H) : Nonempty (G ≃* H) := by
  obtain ⟨N₁, K₁, _, _, _, _, _, _, hN₁, hK₁, θ₁, hθ₁, ⟨e₁⟩⟩ :=
    decomposition.{_, 0, 0} hp hq hlt G hG hnaG
  obtain ⟨N₂, K₂, _, _, _, _, _, _, hN₂, hK₂, θ₂, hθ₂, ⟨e₂⟩⟩ :=
    decomposition.{_, 0, 0} hp hq hlt H hH hnaH
  obtain ⟨e⟩ := semidirect_unique hp hq hN₁ hK₁ hN₂ hK₂ θ₁ θ₂ hθ₁ hθ₂
  exact ⟨e₁.trans (e.trans e₂.symm)⟩

/-- **Nonabelian groups of order `p * q`.** Let `p < q` be primes with `p ∣ q - 1`.
Then there is a nonabelian group of order `p * q`, any two nonabelian groups of order
`p * q` are isomorphic, and every such group is a semidirect product `C_q ⋊[θ] C_p`
of cyclic groups of orders `q` and `p` for a nontrivial homomorphism
`θ : C_p →* MulAut C_q`.
Moreover, for every unit `i` of `ZMod q` of multiplicative order `p`, such a group
is isomorphic to the group with presentation `⟨a, b ∣ a^p = b^q = 1, a * b * a⁻¹ = b^i⟩`,
where the exponent of `b` is the least nonnegative representative `(i : ZMod q).val`.

Nonabelian means `¬ IsMulCommutative G`; `C_n` is formalized as a group with
`IsCyclic` and `Nat.card` equal to `n`. Finiteness (`Fintype`) is supplied following
the source, which works with finite groups throughout.

Source: J. S. Milne, Group Theory, version 4.01 (2025), Example 5.14, p. 82 (using
Summary 3.5, p. 45, and Lemma 3.19, p. 50); p. 13 for the notation `C_n`,
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem nonabelian_order_pq_classification
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hdvd : p ∣ q - 1) :
    (∃ (G : Type*) (_ : Group G) (_ : Fintype G),
      Nat.card G = p * q ∧ ¬ IsMulCommutative G) ∧
    (∀ (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H],
      Nat.card G = p * q → Nat.card H = p * q →
      ¬ IsMulCommutative G → ¬ IsMulCommutative H → Nonempty (G ≃* H)) ∧
    (∀ (G : Type*) [Group G] [Fintype G],
      Nat.card G = p * q → ¬ IsMulCommutative G →
      ∃ (Cq Cp : Type*) (_ : Group Cq) (_ : Group Cp) (_ : Fintype Cq) (_ : Fintype Cp)
        (_ : IsCyclic Cq) (_ : IsCyclic Cp),
        Nat.card Cq = q ∧ Nat.card Cp = p ∧
        ∃ (θ : Cp →* MulAut Cq), θ ≠ 1 ∧ Nonempty (G ≃* (Cq ⋊[θ] Cp))) ∧
    (∀ (G : Type*) [Group G] [Fintype G],
      Nat.card G = p * q → ¬ IsMulCommutative G →
      ∀ (i : (ZMod q)ˣ), orderOf i = p →
        Nonempty (G ≃* PresentedGroup
          ({FreeGroup.of (0 : Fin 2) ^ p, FreeGroup.of (1 : Fin 2) ^ q,
            FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) *
              (FreeGroup.of (0 : Fin 2))⁻¹ *
              ((FreeGroup.of (1 : Fin 2)) ^ (i : ZMod q).val)⁻¹} :
            Set (FreeGroup (Fin 2)))))
    := by
  refine ⟨existence hp hq hdvd, ?_, ?_, ?_⟩
  · intro G H _ _ _ _
    exact uniqueness hp hq hlt G H
  · intro G _ _
    exact decomposition hp hq hlt G
  · intro G _ _ hG hna i hi
    obtain ⟨_, hcard, hnonab⟩ := presentation_card hp hq hlt i hi
    exact uniqueness hp hq hlt G _ hG hcard hna hnonab

end MathlibExt.GroupTheory.NonabelianOrderPQWanted
