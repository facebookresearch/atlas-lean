/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum

/-!
# Proper abelian subgroups in normal subgroups of prime index (Kourovka Problem 2.29)

Bergman and Isaacs' wreath-product counterexample to Kourovka Problem 2.29 uses a finite
nontrivial perfect group. We take it to be $A_5$. For each prime $p$ dividing its order,
we use six copies of $\mathbb{Z}/p\mathbb{Z}$, so that the corresponding coordinate of
augmentation has more elements than $A_5$.

An abelian subgroup outside the base has an element whose image in $A_5$ has order divisible
by a prime $p$. The base elements of that subgroup are constant on the translation orbits
of this image, so their $p$-coordinate augmentation is zero. The augmentation image of the
whole subgroup then has at most $|A_5|$ elements. Its preimage gives a proper normal
overgroup. The base itself is proper and abelian, but its quotient is perfect, so no normal
overgroup of the base can have prime index.

## References

* G. M. Bergman and I. M. Isaacs, letter of 17 June 1974, reproduced in E. I. Khukhro and
  V. D. Mazurov (eds.), *Unsolved Problems in Group Theory: The Kourovka Notebook*, 21st issue,
  Novosibirsk, 2026, Archive of Solved Problems (2nd ed., 1966), Problem 2.29 (p. 212),
  https://arxiv.org/pdf/1401.0300v49#page=212.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.29 (P. G.
Kontorovich, V. T. Nagrebetskiĭ). UnsolvedMath record UM-00700104 (`KOU-2.29`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

open scoped BigOperators Pointwise
open RegularWreathProduct

namespace MathlibExt.GroupTheory.AbelianSubgroupPrimeIndexNormalKourovka2Problem29Wanted

/-- **Augmentation of a regular wreath product with abelian base.** For a finite indexing group
`B`, sum the values of the base function after applying `φ`. Left translation permutes the
indices, so this is a group homomorphism. -/
public def wreathAugmentation {A V B : Type*} [AddCommGroup A] [AddCommGroup V] [Group B]
    [Fintype B] (φ : A →+ V) : (Multiplicative A ≀ᵣ B) →* Multiplicative V where
  toFun g := Multiplicative.ofAdd (∑ b, φ (Multiplicative.toAdd (g.left b)))
  map_one' := by simp
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    change (∑ b, φ ((g * h).left b).toAdd) =
      (∑ b, φ (g.left b).toAdd) + (∑ b, φ (h.left b).toAdd)
    simp only [mul_left, Pi.mul_apply]
    change (∑ b, φ ((g.left b).toAdd + (h.left (g.right⁻¹ * b)).toAdd)) = _
    simp only [map_add, Finset.sum_add_distrib]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft g.right⁻¹) _ _ (fun _ => rfl)

/- The augmentation evaluates by summing the images of the base function. -/
@[simp] public theorem wreathAugmentation_apply {A V B : Type*} [AddCommGroup A]
    [AddCommGroup V] [Group B] [Fintype B] (φ : A →+ V) (g : Multiplicative A ≀ᵣ B) :
    wreathAugmentation φ g = Multiplicative.ofAdd (∑ b, φ (g.left b).toAdd) := by
  rfl

/-- **Augmentation of a function supported at one index.** In a finite regular wreath product,
if the base function is trivial off `b` and equals `ofAdd a` there, its augmentation is `φ a`,
independently of the right projection. -/
public theorem wreathAugmentation_single {A V B : Type*} [AddCommGroup A] [AddCommGroup V]
    [Group B] [Fintype B] [DecidableEq B] (φ : A →+ V) (b : B) (a : A) (q : B) :
    wreathAugmentation φ (⟨Pi.mulSingle b (Multiplicative.ofAdd a), q⟩ : Multiplicative A ≀ᵣ B) =
      Multiplicative.ofAdd (φ a) := by
  simp [Pi.mulSingle_apply, apply_ite]

private lemma wreathAugmentation_surjective {A V B : Type*} [AddCommGroup A] [AddCommGroup V]
    [Group B] [Fintype B] (φ : A →+ V) (hφ : Function.Surjective φ) :
    Function.Surjective (wreathAugmentation (B := B) φ) := by
  classical
  intro v
  obtain ⟨a, ha⟩ := hφ v.toAdd
  exact ⟨⟨Pi.mulSingle 1 (Multiplicative.ofAdd a), 1⟩,
    (wreathAugmentation_single φ 1 a 1).trans (congrArg Multiplicative.ofAdd ha)⟩

-- Take left cosets after inversion, so the powers act on the left of the original indices.
private lemma sum_eq_zero_of_translation_invariant {B : Type*} [Group B] [Fintype B]
    {p : ℕ} {b : B} (hdiv : p ∣ orderOf b) (f : B → ZMod p)
    (hf : ∀ x, f (b⁻¹ * x) = f x) : ∑ x, f x = 0 := by
  classical
  let S := Subgroup.zpowers b
  let stabilizer : Subgroup B :=
    { carrier := {g | ∀ x, f (g * x) = f x}
      one_mem' := by simp
      mul_mem' := fun {g h} hg hh x => by rw [mul_assoc, hg, hh]
      inv_mem' := fun {g} hg x => by simpa using (hg (g⁻¹ * x)).symm }
  have hb : b⁻¹ ∈ stabilizer := hf
  have hs : S ≤ stabilizer := Subgroup.zpowers_le.mpr (stabilizer.inv_mem_iff.mp hb)
  let : Fintype (B ⧸ S) := Fintype.ofFinite _
  let : Fintype S := Fintype.ofFinite _
  calc
    ∑ x, f x = ∑ x : B, f x⁻¹ := Fintype.sum_equiv (Equiv.inv B) _ _ (by simp)
    _ = ∑ q : B ⧸ S, ∑ x : {x : B // (x : B ⧸ S) = q}, f x.val⁻¹ := by
      rw [← Fintype.sum_sigma']
      exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv (QuotientGroup.mk : B → B ⧸ S)).symm
        _ _ (fun _ => rfl)
    _ = ∑ q : B ⧸ S, ∑ s : S, f ((q.out : B) * s)⁻¹ := by
      refine Finset.sum_congr rfl fun q _ => ?_
      let e : {x : B // (x : B ⧸ S) = q} ≃ ((q.out : B) • S : Set B) :=
        Equiv.subtypeEquivRight fun x => by
          rw [← QuotientGroup.eq_class_eq_leftCoset]
          change (x : B ⧸ S) = q ↔ (x : B ⧸ S) = Quotient.mk'' q.out
          rw [Quotient.out_eq']
      exact Fintype.sum_equiv (e.trans (Subgroup.leftCosetEquivSubgroup q.out)) _ _
        (fun x => by simp [e, Subgroup.leftCosetEquivSubgroup])
    _ = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hconstant (s : S) : f ((q.out : B) * s)⁻¹ = f q.out⁻¹ := by
        rw [mul_inv_rev]
        exact hs (S.inv_mem s.property) _
      have hcard : Fintype.card S = orderOf b :=
        (Nat.card_eq_fintype_card (α := S)).symm.trans (Nat.card_zpowers b)
      simp only [hconstant, Finset.sum_const, Finset.card_univ, hcard,
        nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hdiv, zero_mul]

private lemma base_commutes {A B : Type*} [CommGroup A] [Group B]
    {g h : A ≀ᵣ B} (hg : g ∈ (rightHom : A ≀ᵣ B →* B).ker)
    (hh : h ∈ (rightHom : A ≀ᵣ B →* B).ker) : g * h = h * g := by
  have hg' : g.right = 1 := MonoidHom.mem_ker.mp hg
  have hh' : h.right = 1 := MonoidHom.mem_ker.mp hh
  ext b <;> simp [hg', hh', mul_comm]

private lemma mem_ker_augmentation_of_commute {A B : Type*} [AddCommGroup A] [Group B]
    [Fintype B] {p : ℕ} (φ : A →+ (Fin 6 → ZMod p)) {g h : Multiplicative A ≀ᵣ B}
    (hh : h ∈ (rightHom : Multiplicative A ≀ᵣ B →* B).ker)
    (hcomm : g * h = h * g) (hp : p ∣ orderOf g.right) : h ∈ (wreathAugmentation φ).ker := by
  have hh' : h.right = 1 := MonoidHom.mem_ker.mp hh
  have hfixed (b : B) : h.left (g.right⁻¹ * b) = h.left b := by
    have heq := congrArg (fun z : Multiplicative A ≀ᵣ B => z.left b) hcomm
    simp only [mul_left, Pi.mul_apply, hh', inv_one, one_mul] at heq
    rw [mul_comm (h.left b)] at heq
    exact mul_left_cancel heq
  apply MonoidHom.mem_ker.mpr
  rw [wreathAugmentation_apply]
  apply Multiplicative.toAdd.injective
  change (∑ b, φ (h.left b).toAdd) = 0
  ext i
  simp only [Finset.sum_apply, Pi.zero_apply]
  exact sum_eq_zero_of_translation_invariant hp _ (fun b => by rw [hfixed b])

private lemma exists_proper_normal_overgroup {A V B : Type*} [Group A] [CommGroup V] [Group B]
    [Finite B] [Finite V] (π : A →* B) (φ : A →* V) (hφ : Function.Surjective φ)
    (hcard : Nat.card B < Nat.card V) (H : Subgroup A)
    (hker : (π.comp H.subtype).ker ≤ (φ.comp H.subtype).ker) :
    ∃ N : Subgroup A, N.Normal ∧ N ≠ ⊤ ∧ H ≤ N := by
  let πH := π.comp H.subtype
  let φH := φ.comp H.subtype
  let ψ := QuotientGroup.lift πH.ker φH hker
  let I := φH.range
  have hI : Nat.card I ≤ Nat.card B := by
    let e := QuotientGroup.quotientKerEquivRange πH
    have hs : Function.Surjective (ψ.rangeRestrict : H ⧸ πH.ker → ψ.range) :=
      MonoidHom.rangeRestrict_surjective ψ
    have heq : ψ.range = I := by
      change ψ.range = φH.range
      have hcomp : ψ.comp (QuotientGroup.mk' πH.ker) = φH := QuotientGroup.lift_comp_mk' _ _ _
      rw [← hcomp, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr
        (QuotientGroup.mk'_surjective πH.ker), Subgroup.map_top]
    rw [← heq]
    exact (Nat.card_le_card_of_surjective _ hs).trans
      (Nat.card_le_card_of_injective (fun q => (e q : B))
        (Subtype.val_injective.comp e.injective))
  refine ⟨I.comap φ, Subgroup.Normal.comap (inferInstance : I.Normal) φ, ?_, ?_⟩
  · intro heq
    have htop : I = ⊤ := (Subgroup.comap_injective hφ) (by simpa using heq)
    exact (not_le_of_gt hcard) (by simpa [htop, Subgroup.card_top] using hI)
  · intro x hx
    exact ⟨⟨x, hx⟩, rfl⟩

private lemma not_prime_index_of_ker_le {A B : Type*} [Group A] [Group B] [Group.IsPerfect B]
    (π : A →* B) (hπ : Function.Surjective π) (N : Subgroup A) [N.Normal]
    (hN : π.ker ≤ N) : ¬ N.index.Prime := by
  intro hp
  let q := QuotientGroup.mk' N
  let ψ := π.liftOfSurjective hπ ⟨q, by simpa [q] using hN⟩
  have hψ : Function.Surjective ψ := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨π x, by simp [ψ, q]⟩
  let : Group.IsPerfect (A ⧸ N) := Group.IsPerfect.ofSurjective hψ
  let : Fact N.index.Prime := ⟨hp⟩
  let : IsMulCommutative (A ⧸ N) := (isCyclic_of_prime_card N.index_eq_card.symm).isMulCommutative
  let : Subsingleton (A ⧸ N) := Group.IsPerfect.subsingleton_of_isMulCommutative
  exact hp.ne_one (N.index_eq_card.trans Nat.card_unique)

private abbrev AltFive := alternatingGroup (Fin 5)
private abbrev PrimeOfSixty := ↥(60 : ℕ).primeFactors
private abbrev Lamps := Multiplicative (∀ p : PrimeOfSixty, Fin 6 → ZMod p.val)

private lemma altFive_card : Nat.card AltFive = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

private lemma altFive_perfect : Group.IsPerfect AltFive :=
  ⟨commutator_alternatingGroup_eq_top (by simp)⟩

private lemma augmentation_card (p : PrimeOfSixty) :
    Nat.card AltFive < Nat.card (Multiplicative (Fin 6 → ZMod p.val)) := by
  have hp := (Nat.mem_primeFactors.mp p.property).1
  let : NeZero p.val := ⟨hp.ne_zero⟩
  rw [altFive_card, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  exact (by decide : 60 < 2 ^ 6).trans_le (Nat.pow_le_pow_left hp.two_le _)

private lemma counterexample :
    (∀ H : Subgroup (Lamps ≀ᵣ AltFive), (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) →
      ∃ N : Subgroup (Lamps ≀ᵣ AltFive), N.Normal ∧ N ≠ ⊤ ∧ H ≤ N) ∧
    ∃ F : Subgroup (Lamps ≀ᵣ AltFive), F ≠ ⊤ ∧ (∀ x ∈ F, ∀ y ∈ F, x * y = y * x) ∧
      ∀ N : Subgroup (Lamps ≀ᵣ AltFive), N.Normal → F ≤ N → ¬ N.index.Prime := by
  classical
  let : Fintype AltFive := Fintype.ofFinite _
  let (p : PrimeOfSixty) : NeZero p.val := ⟨(Nat.mem_primeFactors.mp p.property).1.ne_zero⟩
  let π : Lamps ≀ᵣ AltFive →* AltFive := rightHom
  have hπ : Function.Surjective π := fun b => ⟨inl b, fun_id b⟩
  have hbase : π.ker ≠ ⊤ := by
    intro heq
    have htriv : Subsingleton AltFive := ⟨fun b c => by
      obtain ⟨g, rfl⟩ := hπ b
      obtain ⟨h, rfl⟩ := hπ c
      have hall (x) : π x = 1 := MonoidHom.mem_ker.mp (by simp [heq])
      rw [hall, hall]⟩
    exact (by decide : 60 ≠ 1) (altFive_card.symm.trans Nat.card_unique)
  constructor
  · intro H hcomm
    by_cases hH : H ≤ π.ker
    · exact ⟨π.ker, inferInstance, hbase, hH⟩
    obtain ⟨g, hgH, hg⟩ := IsConcreteLE.not_le_iff_exists.mp hH
    have hg' : g.right ≠ 1 := fun h => hg (MonoidHom.mem_ker.mpr h)
    obtain ⟨p, hprime, hdvd⟩ := Nat.exists_prime_and_dvd (fun h => hg' (orderOf_eq_one_iff.mp h))
    have hp60 : p ∣ 60 := hdvd.trans (altFive_card ▸ orderOf_dvd_natCard g.right)
    let i : PrimeOfSixty := ⟨p, Nat.mem_primeFactors.mpr ⟨hprime, hp60, by decide⟩⟩
    let φ : (∀ p : PrimeOfSixty, Fin 6 → ZMod p.val) →+ (Fin 6 → ZMod i.val) :=
      { toFun := fun a => a i, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hφ : Function.Surjective φ := by
      intro v
      let w : (p : PrimeOfSixty) → Fin 6 → ZMod p.val := Pi.single i v
      refine ⟨w, ?_⟩
      change w i = v
      simp [w]
    refine exists_proper_normal_overgroup π (wreathAugmentation φ)
      (wreathAugmentation_surjective φ hφ) (augmentation_card i) H ?_
    intro x hx
    exact mem_ker_augmentation_of_commute φ (g := g) hx (hcomm g hgH x x.property) hdvd
  · let : Group.IsPerfect AltFive := altFive_perfect
    exact ⟨π.ker, hbase, fun _ hx _ hy => base_commutes hx hy, fun N _ =>
      not_prime_index_of_ker_le π hπ N⟩

@[expose] public section

/-- Kourovka 2.29 (P. G. Kontorovich, V. T. Nagrebetskiĭ): a finite group in which every proper
abelian subgroup lies in a proper normal subgroup is the same as a finite group in which every
proper abelian subgroup lies in a normal subgroup of prime index. -/
def abelianInProperNormalIffPrimeIndex : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    (∀ A : Subgroup G, A ≠ ⊤ → (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) →
      ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ A ≤ N) ↔
    (∀ A : Subgroup G, A ≠ ⊤ → (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) →
      ∃ N : Subgroup G, N.Normal ∧ N.index.Prime ∧ A ≤ N)

/--
The Kourovka Archive answers 2.29 "No" with the Bergman-Isaacs example `A ≀ B`, `B`
finite perfect of rank `r` and `A = ⊕_{p ∣ |B|} (ℤ/pℤ)^{r+1}`: every proper abelian subgroup lies in
a proper normal subgroup, but the base group lies in no proper normal subgroup of prime index, since
the quotient by it is `B = [B, B]`. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved
Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of
Solved Problems, Problem 2.29 (P. G. Kontorovich, V. T. Nagrebetskiĭ); resolution: G. M. Bergman and
I. M. Isaacs, letter of 17 June 1974, Kourovka Archive, Problem 2.29: No; for a finite perfect group
B ≠ 1 of rank r and A = ⊕_{p ∣ |B|} (ℤ/pℤ)^{r+1}, the wreath product A ≀ B has every proper abelian
subgroup in a proper normal subgroup, while its base group is in no proper normal subgroup of prime
index, https://arxiv.org/abs/1401.0300v49.
-/
public theorem abelianInProperNormalIffPrimeIndex_refuted :
    ¬ abelianInProperNormalIffPrimeIndex := by
  intro h
  let (p : PrimeOfSixty) : NeZero p.val := ⟨(Nat.mem_primeFactors.mp p.property).1.ne_zero⟩
  have h' := h (Lamps ≀ᵣ AltFive)
  obtain ⟨hall, F, hF, hab, hno⟩ := counterexample
  obtain ⟨N, hN, hind, hle⟩ := h'.mp (fun H _ => hall H) F hF hab
  exact hno N hN hle hind

end

end MathlibExt.GroupTheory.AbelianSubgroupPrimeIndexNormalKourovka2Problem29Wanted
