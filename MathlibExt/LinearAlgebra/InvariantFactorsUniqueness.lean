/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Uniqueness of invariant factors over a principal ideal domain

For decompositions into a finite free part and cyclic quotients with nonzero nonunit moduli
in a divisibility chain, the free rank, the number of cyclic factors, and their principal ideals
are invariants of the module. The proof detects the powers of each prime by taking successive
layers of its action and measuring their dimensions over the residue field.

## References

* Paul Garrett, *Abstract Algebra*, §10.1, Theorem 1.0.1.
* Keith Conrad, *Modules over a PID*, Lemma 1.1 and §4.
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.InvariantFactors

variable {R : Type*} [CommRing R]

private abbrev Cyclic (a : R) := R ⧸ Ideal.span ({a} : Set R)

-- A constituent contributes one residue-field coordinate exactly when this prime power divides it.
private abbrev Survivors {ι : Type*} (a : ι → R) (p : R) (j : ℕ) :=
  {i : ι // p ^ (j + 1) ∣ a i}

private theorem cyclic_mk_smul (a r x : R) :
    r • Ideal.Quotient.mk (Ideal.span ({a} : Set R)) x =
      Ideal.Quotient.mk (Ideal.span ({a} : Set R)) (r * x) := rfl

private def residueMap {a p : R} (h : p ∣ a) : Cyclic a →ₗ[R] Cyclic p :=
  Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr h)

private theorem residueMap_mk {a p x : R} (h : p ∣ a) :
    residueMap h (Ideal.Quotient.mk (Ideal.span ({a} : Set R)) x) =
      Ideal.Quotient.mk (Ideal.span ({p} : Set R)) x := rfl

private theorem residueMap_surjective {a p : R} (h : p ∣ a) :
    Function.Surjective (residueMap h) := by
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk _ r, residueMap_mk h⟩

variable [IsDomain R]

private theorem residueMap_zero_iff {a p : R} (hp : Prime p) (j : ℕ)
    (ha : p ^ (j + 1) ∣ a) (x : Cyclic a) :
    residueMap ((dvd_pow_self p (Nat.succ_ne_zero j)).trans ha) x = 0 ↔
      ∃ y : Cyclic a, p ^ j • (x - p • y) = 0 := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [residueMap_mk, Ideal.Quotient.eq_zero_iff_dvd]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨Ideal.Quotient.mk _ v, by rw [cyclic_mk_smul, sub_self, smul_zero]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [cyclic_mk_smul, ← map_sub, cyclic_mk_smul, Ideal.Quotient.eq_zero_iff_dvd] at hy
    have hd : p ^ j * p ∣ p ^ j * (u - p * v) := by
      rw [← pow_succ]
      exact ha.trans hy
    have hz : p ∣ u - p * v := (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hd
    have he : p ∣ (u - p * v) + p * v := dvd_add hz (dvd_mul_right p v)
    simpa only [sub_add_cancel] using he

variable [IsPrincipalIdealRing R]

private theorem inactive_coordinate {a p : R} (hp : Prime p) (j : ℕ)
    (ha : ¬p ^ (j + 1) ∣ a) (x : Cyclic a) :
    ∃ y : Cyclic a, p ^ j • (x - p • y) = 0 := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ dvd_zero _)
  obtain ⟨k, c, hc, hfac⟩ := WfDvdMonoid.max_power_factor ha0 hp.irreducible
  have hk : k ≤ j := by
    by_contra! hj
    apply ha
    rw [hfac]
    exact (pow_dvd_pow p (Nat.succ_le_of_lt hj)).trans (dvd_mul_right _ _)
  obtain ⟨u, v, huv⟩ := hp.coprime_iff_not_dvd.mpr hc
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Ideal.Quotient.mk _ (u * z), ?_⟩
  rw [cyclic_mk_smul, ← map_sub, cyclic_mk_smul, Ideal.Quotient.eq_zero_iff_dvd]
  have hz : z - p * (u * z) = v * c * z := by
    linear_combination -z * huv
  obtain ⟨w, hw⟩ := pow_dvd_pow p hk
  refine ⟨w * v * z, ?_⟩
  rw [hz, hfac, hw]
  ring

private noncomputable def residueCoordinates {ι : Type*} (a : ι → R) (p : R) (j : ℕ) :
    (∀ i, Cyclic (a i)) →ₗ[R] (Survivors a p j → Cyclic p) :=
  LinearMap.pi fun i : Survivors a p j =>
    (residueMap ((dvd_pow_self p (Nat.succ_ne_zero j)).trans i.property)).comp
      (LinearMap.proj i.val)

omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem residueCoordinates_surjective {ι : Type*} (a : ι → R) (p : R) (j : ℕ) :
    Function.Surjective (residueCoordinates a p j) := by
  classical
  intro x
  let y (i : ι) : Cyclic (a i) :=
    if hi : p ^ (j + 1) ∣ a i then
      (residueMap_surjective ((dvd_pow_self p (Nat.succ_ne_zero j)).trans hi) (x ⟨i, hi⟩)).choose
    else 0
  refine ⟨y, funext fun i => ?_⟩
  change residueMap ((dvd_pow_self p (Nat.succ_ne_zero j)).trans i.property) (y i.val) = x i
  simp only [y, dite_eq_left i.property]
  exact (residueMap_surjective ((dvd_pow_self p (Nat.succ_ne_zero j)).trans i.property)
    (x i)).choose_spec

private theorem residueCoordinates_zero_iff {ι : Type*} (a : ι → R) {p : R} (hp : Prime p)
    (j : ℕ) (x : ∀ i, Cyclic (a i)) : residueCoordinates a p j x = 0 ↔
      ∃ y : ∀ i, Cyclic (a i), p ^ j • (x - p • y) = 0 := by
  classical
  constructor
  · intro hx
    have hh (i : ι) : ∃ y : Cyclic (a i), p ^ j • (x i - p • y) = 0 := by
      by_cases hi : p ^ (j + 1) ∣ a i
      · exact (residueMap_zero_iff hp j hi (x i)).mp (congrFun hx ⟨i, hi⟩)
      · exact inactive_coordinate hp j hi (x i)
    choose y hy using hh
    exact ⟨y, funext hy⟩
  · rintro ⟨y, hy⟩
    exact funext fun i => (residueMap_zero_iff hp j i.property (x i.val)).mpr
      ⟨y i.val, congrFun hy i.val⟩

private theorem residue_card_eq {ι κ : Type*} [Finite ι] [Finite κ] (a : ι → R) (b : κ → R)
    (e : (∀ i, Cyclic (a i)) ≃ₗ[R] (∀ i, Cyclic (b i))) {p : R} (hp : Prime p) (j : ℕ) :
    Nat.card (Survivors a p j) = Nat.card (Survivors b p j) := by
  classical
  let : Fintype (Survivors a p j) := Fintype.ofFinite _
  let : Fintype (Survivors b p j) := Fintype.ofFinite _
  let fa := residueCoordinates a p j
  let fb := (residueCoordinates b p j).comp e.toLinearMap
  -- The two maps have the same kernel: the defining congruence uses only scalar multiplication.
  have hk : LinearMap.ker fa = LinearMap.ker fb := by
    ext x
    change fa x = 0 ↔ fb x = 0
    change residueCoordinates a p j x = 0 ↔ residueCoordinates b p j (e x) = 0
    rw [residueCoordinates_zero_iff a hp j, residueCoordinates_zero_iff b hp j]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨e y, by simpa only [map_smul, map_sub, map_zero] using congrArg e hy⟩
    · rintro ⟨y, hy⟩
      refine ⟨e.symm y, e.injective ?_⟩
      simpa only [map_smul, map_sub, LinearEquiv.apply_symm_apply, map_zero] using hy
  let ea := fa.quotKerEquivOfSurjective (residueCoordinates_surjective a p j)
  let eb := fb.quotKerEquivOfSurjective ((residueCoordinates_surjective b p j).comp e.surjective)
  let er : (Survivors a p j → Cyclic p) ≃ₗ[R] (Survivors b p j → Cyclic p) :=
    ea.symm.trans ((Submodule.quotEquivOfEq _ _ hk).trans eb)
  have : (Ideal.span ({p} : Set R)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  let : Field (Cyclic p) := Ideal.Quotient.field _
  let ef : (Survivors a p j → Cyclic p) ≃ₗ[Cyclic p] (Survivors b p j → Cyclic p) :=
    { er.toAddEquiv with
      map_smul' := fun c x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact er.map_smul r x }
  simpa only [Module.finrank_pi, Nat.card_eq_fintype_card] using ef.finrank_eq

private abbrev moduli {k : ℕ} (r : ℕ) (a : Fin k → R) : Fin r ⊕ Fin k → R :=
  Sum.elim (fun _ => 0) a

private noncomputable def decompositionPi {r k : ℕ} (a : Fin k → R) :
    ((Fin r → R) × (∀ i, Cyclic (a i))) ≃ₗ[R] (∀ i, Cyclic (moduli r a i)) := by
  let q : Submodule R R := Ideal.span ({(0 : R)} : Set R)
  have hq : q = ⊥ := Ideal.span_singleton_zero
  let e₀ : Cyclic (0 : R) ≃ₗ[R] R := q.quotEquivOfEqBot hq
  let e : (∀ i, Cyclic (moduli r a i)) ≃
      ((Fin r → Cyclic (0 : R)) × (∀ i, Cyclic (a i))) :=
    Equiv.sumPiEquivProdPi (fun i : Fin r ⊕ Fin k => Cyclic (moduli r a i))
  let E : (∀ i, Cyclic (moduli r a i)) ≃ₗ[R]
      ((Fin r → Cyclic (0 : R)) × (∀ i, Cyclic (a i))) :=
    { e with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let base : (Fin r → R) ≃ₗ[R] (Fin r → Cyclic (0 : R)) :=
    LinearEquiv.piCongrRight fun _ => e₀.symm
  exact (base.prodCongr (LinearEquiv.refl R (∀ i, Cyclic (a i)))).trans E.symm

omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem residue_card_moduli {r k : ℕ} (a : Fin k → R) (p : R) (j : ℕ) :
    Nat.card (Survivors (moduli r a) p j) = r + Nat.card (Survivors a p j) := by
  classical
  let e : Survivors (moduli r a) p j ≃ (Fin r ⊕ Survivors a p j) :=
    Equiv.subtypeSum.trans ((Equiv.subtypeUnivEquiv fun _ => dvd_zero _).sumCongr (Equiv.refl _))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] using Nat.card_congr e

omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem survivor_card_le {k : ℕ} (a : Fin k → R) (p : R) (j : ℕ) :
    Nat.card (Survivors a p j) ≤ k := by
  classical
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    Fintype.card_le_of_injective (Subtype.val : Survivors a p j → Fin k) Subtype.val_injective

omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem survivor_card_eq_all {k : ℕ} (a : Fin k → R) (p : R) (j : ℕ)
    (h : ∀ i, p ^ (j + 1) ∣ a i) : Nat.card (Survivors a p j) = k :=
  (Nat.card_congr (Equiv.subtypeUnivEquiv h)).trans (Nat.card_fin k)

omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem survivor_card_eq_zero {k : ℕ} (a : Fin k → R) (p : R) (j : ℕ)
    (h : ∀ i, ¬p ^ (j + 1) ∣ a i) : Nat.card (Survivors a p j) = 0 := by
  classical
  have : IsEmpty (Survivors a p j) := ⟨fun i => h i.val i.property⟩
  simp [Nat.card_eq_fintype_card]

private theorem length_le_of_survivor_counts {k l : ℕ} (a : Fin k → R) (b : Fin l → R)
    (ha₀ : ∀ i, a i ≠ 0) (ha₁ : ∀ i, ¬ IsUnit (a i))
    (ha : ∀ i j, i ≤ j → a i ∣ a j)
    (h : ∀ p, Prime p → ∀ j, Nat.card (Survivors a p j) = Nat.card (Survivors b p j)) : k ≤ l := by
  by_cases hk : 0 < k
  · let i : Fin k := ⟨0, hk⟩
    obtain ⟨p, hp, hpa⟩ := WfDvdMonoid.exists_irreducible_factor (ha₁ i) (ha₀ i)
    have hall : ∀ j : Fin k, p ^ (0 + 1) ∣ a j := fun j => by
      simp only [Nat.zero_add, pow_one]
      exact hpa.trans (ha i j (Nat.zero_le _))
    exact (survivor_card_eq_all a p 0 hall).symm.le.trans
      ((h p hp.prime 0).le.trans (survivor_card_le b p 0))
  · omega

private theorem ordered_predicates_eq_of_card {k : ℕ} (P Q : Fin k → Prop)
    (hP : ∀ i j, i ≤ j → P i → P j) (hQ : ∀ i j, i ≤ j → Q i → Q j)
    (h : Nat.card {i // P i} = Nat.card {i // Q i}) (i : Fin k) : P i ↔ Q i := by
  classical
  let s := Finset.univ.filter P
  let t := Finset.univ.filter Q
  have hst : s.card = t.card := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h
  have hc : s ⊆ t ∨ t ⊆ s := by
    by_contra! hn
    obtain ⟨x, hx, hxn⟩ := Finset.not_subset.mp hn.1
    obtain ⟨y, hy, hyn⟩ := Finset.not_subset.mp hn.2
    simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at hx hxn hy hyn
    rcases le_total x y with hxy | hyx
    · exact hyn (hP x y hxy hx)
    · exact hxn (hQ y x hyx hy)
  have he : s = t := hc.elim (fun hsub => Finset.eq_of_subset_of_card_le hsub hst.ge)
    (fun hsub => (Finset.eq_of_subset_of_card_le hsub hst.le).symm)
  simpa only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] using
    (show i ∈ s ↔ i ∈ t from he ▸ Iff.rfl)

private noncomputable def freeWhenNoFactors (r : ℕ) (a : Fin 0 → R) :
    ((Fin r → R) × (∀ i, Cyclic (a i))) ≃ₗ[R] (Fin r → R) :=
  LinearEquiv.ofBijective (LinearMap.fst R _ _)
    ⟨fun _ _ h => Prod.ext h (funext fun i => i.elim0), fun x => ⟨(x, 0), rfl⟩⟩

/-- The free rank and ordered nonzero nonunit invariant factors of a module over a PID
are unique. The cyclic factors in two presentations of the same module have the same length
and corresponding moduli are associated. -/
theorem invariantFactors_unique {M : Type*} [AddCommGroup M] [Module R M]
    {r s k l : ℕ} (a : Fin k → R) (b : Fin l → R)
    (ha₀ : ∀ i, a i ≠ 0) (hb₀ : ∀ i, b i ≠ 0)
    (ha₁ : ∀ i, ¬ IsUnit (a i)) (hb₁ : ∀ i, ¬ IsUnit (b i))
    (ha : ∀ i j, i ≤ j → a i ∣ a j) (hb : ∀ i j, i ≤ j → b i ∣ b j)
    (ea : M ≃ₗ[R] (Fin r → R) × (∀ i, R ⧸ Ideal.span ({a i} : Set R)))
    (eb : M ≃ₗ[R] (Fin s → R) × (∀ i, R ⧸ Ideal.span ({b i} : Set R))) :
    r = s ∧ ∃ h : k = l, ∀ i : Fin k, Associated (a i) (b (Fin.cast h i)) := by
  classical
  by_cases hprime : ∃ p : R, Prime p
  · let e := (decompositionPi a).symm.trans ((ea.symm.trans eb).trans (decompositionPi b))
    have hprofile (p : R) (hp : Prime p) (j : ℕ) :
        r + Nat.card (Survivors a p j) = s + Nat.card (Survivors b p j) := by
      simpa only [residue_card_moduli] using residue_card_eq (moduli r a) (moduli s b) e hp j
    obtain ⟨p, hp⟩ := hprime
    let d := (∏ i, a i) * (∏ i, b i)
    have hd (i : Fin k) : a i ∣ d :=
      (Finset.dvd_prod_of_mem a (Finset.mem_univ i)).trans (dvd_mul_right _ _)
    have hd' (i : Fin l) : b i ∣ d :=
      (Finset.dvd_prod_of_mem b (Finset.mem_univ i)).trans (dvd_mul_left _ _)
    have hd₀ : d ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ha₀ i)
      (Finset.prod_ne_zero_iff.mpr fun i _ => hb₀ i)
    obtain ⟨j, c, hc, hj⟩ := WfDvdMonoid.max_power_factor hd₀ hp.irreducible
    have hnd : ¬ p ^ (j + 1) ∣ d := by
      rw [hj, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)]
      exact hc
    have hrs : r = s := by
      simpa only [survivor_card_eq_zero a p j (fun i h => hnd (h.trans (hd i))),
        survivor_card_eq_zero b p j (fun i h => hnd (h.trans (hd' i))), Nat.add_zero] using
        hprofile p hp j
    have hcounts (q : R) (hq : Prime q) (n : ℕ) :
        Nat.card (Survivors a q n) = Nat.card (Survivors b q n) := by
      simpa only [hrs, Nat.add_left_cancel_iff] using hprofile q hq n
    have hkl := le_antisymm (length_le_of_survivor_counts a b ha₀ ha₁ ha hcounts)
      (length_le_of_survivor_counts b a hb₀ hb₁ hb (fun q hq n => (hcounts q hq n).symm))
    subst l
    refine ⟨hrs, rfl, fun i => ?_⟩
    apply (UniqueFactorizationMonoid.associated_iff_multiplicity_eq (ha₀ i) (hb₀ i)).mpr
    intro q hq
    have hpow (n : ℕ) : q ^ n ∣ a i ↔ q ^ n ∣ b i := by
      cases n with
      | zero => simp
      | succ n =>
          exact ordered_predicates_eq_of_card (fun j => q ^ (n + 1) ∣ a j)
            (fun j => q ^ (n + 1) ∣ b j) (fun i j h h' => h'.trans (ha i j h))
            (fun i j h h' => h'.trans (hb i j h)) (hcounts q hq n) i
    have hA := (FiniteMultiplicity.of_prime_left hq (ha₀ i)).emultiplicity_eq_multiplicity
    have hB := (FiniteMultiplicity.of_prime_left hq (hb₀ i)).emultiplicity_eq_multiplicity
    simp only [pow_dvd_iff_le_emultiplicity, hA, hB, ENat.natCast_le_natCast] at hpow
    exact le_antisymm ((hpow _).mp le_rfl) ((hpow _).mpr le_rfl)
  · have empty {n : ℕ} (c : Fin n → R) (hc₀ : ∀ i, c i ≠ 0)
        (hc₁ : ∀ i, ¬ IsUnit (c i)) : n = 0 := by
      by_contra! hn
      let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      obtain ⟨p, hp, _⟩ := WfDvdMonoid.exists_irreducible_factor (hc₁ i) (hc₀ i)
      exact hprime ⟨p, hp.prime⟩
    have hk := empty a ha₀ ha₁
    have hl := empty b hb₀ hb₁
    subst k
    subst l
    let e := (freeWhenNoFactors r a).symm.trans ((ea.symm.trans eb).trans (freeWhenNoFactors s b))
    refine ⟨?_, rfl, fun i => i.elim0⟩
    simpa only [Module.finrank_pi, Fintype.card_fin] using e.finrank_eq

end MathlibExt.LinearAlgebra.InvariantFactors
