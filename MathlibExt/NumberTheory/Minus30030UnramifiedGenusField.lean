/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.HilbertClassField
public import Mathlib.NumberTheory.NumberField.ExistsRamified
public import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Ideal.Int
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.Tactic

/-!
# An explicit unramified genus extension of the quadratic field of radicand −30030

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Remark 3.22.
-/
open NumberField IntermediateField Polynomial Module Ideal
open scoped IntermediateField Pointwise
namespace NumberField
private abbrev Idx :=
  Fin 6

private def d : Idx → ℤ :=
  ![2, -3, 5, -7, -11, 13]

private def pAt (i : Idx) :=
  (d i).natAbs

private lemma distinctP : Function.Injective pAt := by decide +kernel

private lemma primeP (i : Idx) : (pAt i).Prime :=
  (by decide +kernel : ∀ j : Idx, (pAt j).Prime) i

private lemma prodD : ∏ i : Idx, d i = -30030 := by decide +kernel

private abbrev qid (p : ℕ) :=
  Ideal.span {(p : ℤ)}

private noncomputable abbrev Ω :=
  AlgebraicClosure ℚ

private noncomputable def rad (i : Idx) : Ω :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (d i : Ω) (by decide : 0 < 2))

private lemma sqRad (i : Idx) : rad i ^ 2 = (d i : Ω) :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (d i : Ω) (by decide : 0 < 2))

private noncomputable abbrev L :=
  IntermediateField.adjoin ℚ (Set.range rad)

private noncomputable abbrev r (i : Idx) : L :=
  ⟨rad i, subset_adjoin _ _ (Set.mem_range_self i)⟩

private lemma sqR (i : Idx) : r i ^ 2 = (d i : L) :=
  Subtype.ext (sqRad i)

private lemma rnz (i : Idx) : r i ≠ 0 := fun e => by
  have h := sqR i
  rw [e, zero_pow (by decide : 2 ≠ 0)] at h
  have ne := (by decide +kernel : ∀ j : Idx, d j ≠ 0) i
  exact ne (Int.cast_eq_zero.mp h.symm)

private noncomputable abbrev t : L :=
  ∏ i : Idx, r i

private noncomputable abbrev K :=
  ℚ⟮t⟯

private lemma tSq : t ^ 2 = (-30030 : L) := by
  simp only [t, ← Finset.prod_pow, sqR, ← Int.cast_prod, prodD, Int.cast_neg,
    Int.cast_ofNat]

private lemma adjoinAll : IntermediateField.adjoin ℚ (Set.range r) = ⊤ := by
  apply IntermediateField.map_injective L.val
  rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
    L.fieldRange_val]
  rfl

private noncomputable local instance genusAbsoluteNumberField : NumberField L :=
  { to_charZero := inferInstance,
    to_finiteDimensional :=
      IntermediateField.finiteDimensional_adjoin fun x _ =>
        Algebra.IsIntegral.isIntegral (R := ℚ) x }

private noncomputable local instance genusQuadraticNumberField : NumberField K :=
  { to_charZero := inferInstance,
    to_finiteDimensional :=
      IntermediateField.adjoin.finiteDimensional
        (Algebra.IsIntegral.isIntegral (R := ℚ) t) }

private lemma signed {F : Type*} [Field F] {a b : F} (e : a ^ 2 = b ^ 2) :
    a = b ∨ a = -b :=
  sq_eq_sq_iff_eq_or_eq_neg.mp e

private lemma normalL : Normal ℚ L := by
  apply normal_iff_forall_map_le'.mpr; intro g; rw [IntermediateField.adjoin_map]
  apply IntermediateField.adjoin_le_iff.mpr; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  have e : (g (rad i)) ^ 2 = (rad i) ^ 2 := by rw [← map_pow, sqRad, map_intCast]
  change g (rad i) ∈ L; rcases signed e with h | h
  · rw [h]; exact (r i).prop
  · rw [h]; exact L.neg_mem (r i).prop

private local instance genusAbsoluteGalois : IsGalois ℚ L :=
  { to_isSeparable := inferInstance, to_normal := normalL }

private lemma rootSign (g : Gal(L/ℚ)) (i : Idx) : g (r i) = r i ∨ g (r i) = -r i :=
  signed (by rw [← map_pow, sqR, map_intCast])

private lemma extRoots {g h : Gal(L/ℚ)} (eq : ∀ i, g (r i) = h (r i)) : g = h := by
  apply AlgEquiv.coe_toAlgHom_injective; apply IntermediateField.adjoin_algHom_ext ℚ
  rintro _ ⟨i, rfl⟩; exact eq i

private lemma integralR (i : Idx) : IsIntegral ℤ (r i) :=
  ⟨X ^ 2 - C (d i), monic_X_pow_sub_C _ (by decide : 2 ≠ 0), by
    change aeval (r i) (X ^ 2 - C (d i) : ℤ[X]) = 0
    rw [map_sub, map_pow, aeval_X, aeval_C, sqR]; simp⟩

private noncomputable abbrev ri (i : Idx) : 𝓞 L :=
  ⟨r i, integralR i⟩

private lemma sqRi (i : Idx) : ri i ^ 2 = (d i : 𝓞 L) :=
  Subtype.ext (sqR i)

private lemma halfIntegral (i : Idx) (hi : i ≠ 0) : IsIntegral ℤ ((1 + r i) / 2) := by
  have multiple :=
    (by decide +kernel : ∀ j : Idx, j ≠ 0 → 1 - d j = 4 * ((1 - d j) / 4)) i hi
  refine ⟨X ^ 2 - X + C ((1 - d i) / 4), by monicity!, ?_⟩
  have eq := congrArg (fun n : ℤ => (n : L)) multiple; push_cast at eq
  change aeval ((1 + r i) / 2) (X ^ 2 - X + C ((1 - d i) / 4) : ℤ[X]) = 0
  simp only [map_add, map_sub, map_pow, aeval_X, eq_intCast, map_intCast]
  linear_combination (norm := ring) (sqR i) / 4 - eq / 4

private lemma flipPrime (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 L)) [P.IsMaximal]
    [P.LiesOver (qid p)] (g : Gal(L/ℚ)) (hg : g ∈ P.inertia Gal(L/ℚ)) (i : Idx)
    (move : g (r i) ≠ r i) : p = pAt i := by
  have neg := (rootSign g i).resolve_left move
  have mem : (d i : 𝓞 L) ∈ P := by
    by_cases h : i = 0
    · subst i; have z := (Ideal.mem_inertia.mp hg) (ri 0)
      have id : g • ri 0 - ri 0 = -(2 * ri 0) := by
        apply Subtype.ext
        change g (r 0) - r 0 = -(2 * r 0); rw [neg]; ring
      rw [id, Ideal.neg_mem_iff] at z
      rcases (inferInstance : P.IsPrime).mem_or_mem z with two | root
      · exact two
      · rw [← sqRi]; exact Ideal.pow_mem_of_mem P root _ (by decide)
    · let u : 𝓞 L := ⟨_, halfIntegral i h⟩; have z := (Ideal.mem_inertia.mp hg) u
      have id : g • u - u = -ri i := by
        apply Subtype.ext
        change g ((1 + r i) / 2) - (1 + r i) / 2 = -r i
        rw [map_div₀, map_add, map_one, map_ofNat, neg]; ring
      rw [id, Ideal.neg_mem_iff] at z; rw [← sqRi]
      exact Ideal.pow_mem_of_mem P z _ (by decide)
  have m : d i ∈ P.under ℤ := by
    change algebraMap ℤ (𝓞 L) (d i) ∈ P
    simpa only [eq_intCast] using mem
  rw [← P.over_def (qid p), Ideal.mem_span_singleton] at m
  have dv := Int.natAbs_dvd_natAbs.mpr m; change p ∣ pAt i at dv
  exact ((Nat.dvd_prime (primeP i)).mp dv).resolve_left (Fact.out : Nat.Prime p).ne_one

private abbrev AG :=
  Gal(L/ℚ)

private abbrev Sgn :=
  Multiplicative (ZMod 2)

open Classical in
private noncomputable def signs : AG →* (Idx → Sgn)
    where
  toFun g i := Multiplicative.ofAdd (if g (r i) = r i then 0 else 1)
  map_one' := by
    funext i
    change Multiplicative.ofAdd (if (1 : AG) (r i) = r i then 0 else 1) = 1; simp
  map_mul' g
    h := by
    funext i
    change
      Multiplicative.ofAdd (if g (h (r i)) = r i then 0 else 1) =
        Multiplicative.ofAdd
          ((if g (r i) = r i then 0 else 1) + (if h (r i) = r i then 0 else 1))
    have ne : -r i ≠ r i := fun he => rnz i (by linear_combination -he / 2)
    rcases rootSign g i with a | a <;> rcases rootSign h i with b | b <;>
      simp only [b, a, map_neg, neg_neg, ite_true, ite_false, ne] <;> decide

private lemma fixedIff (g : AG) (i : Idx) : signs g i = 1 ↔ g (r i) = r i := by
  classical change (Multiplicative.ofAdd (if g (r i) = r i then 0 else 1) : Sgn) = 1 ↔ _
  split <;> simp_all

private lemma signsInj : Function.Injective signs := by
  apply (injective_iff_map_eq_one signs).mpr; intro g h; apply extRoots; intro i
  exact (fixedIff g i).mp (congrFun h i)

private lemma inertiaCard {A F : Type*} [Field A] [Field F] [NumberField A]
    [NumberField F] [Algebra A F] [IsGalois A F] (Q : Ideal (𝓞 F)) [Q.IsMaximal] :
    Nat.card (Q.inertia Gal(F/A)) = Q.ramificationIdx (𝓞 A) := by
  let P := Q.under (𝓞 A); have := IsGaloisGroup.of_isFractionRing Gal(F/A) (𝓞 A) (𝓞 F) A F
  exact
    (Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(F/A)) P Q).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx P Q Gal(F/A))

private lemma absCard (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 L)) [P.IsMaximal]
    [P.LiesOver (qid p)] : Nat.card (P.inertia AG) = P.ramificationIdx ℤ := by
  let q := qid p; have qm := Int.ideal_span_isMaximal_of_prime p
  have := IsGaloisGroup.of_isFractionRing AG ℤ (𝓞 L) ℚ L
  exact
    (Ideal.card_inertia_eq_ramificationIdxIn (G := AG) q P).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx q P AG)

-- The square of the principal radical ideal is the extended rational prime.
private lemma ramEven (i : Idx) (P : Ideal (𝓞 L)) [P.IsMaximal]
    [P.LiesOver (qid (pAt i))] : 2 ∣ P.ramificationIdx ℤ := by
  classical
  let q := qid (pAt i); let J := Ideal.span ({ri i} : Set (𝓞 L))
  have eq : q.map (algebraMap ℤ (𝓞 L)) = J ^ 2 := by
    rw [Ideal.span_singleton_pow, sqRi]
    simp only [q, qid, Ideal.map_span, Set.image_singleton]
    change Ideal.span {((d i).natAbs : 𝓞 L)} = Ideal.span {(d i : 𝓞 L)}
    rcases le_total 0 (d i) with h | h
    · have v := Int.natCast_natAbs (d i); rw [abs_of_nonneg h] at v
      exact congrArg (fun n : ℤ => Ideal.span {(n : 𝓞 L)}) v
    · have v := Int.natCast_natAbs (d i); rw [abs_of_nonpos h] at v
      simpa only [Int.cast_natCast, Int.cast_neg, Ideal.span_singleton_neg] using
        congrArg (fun n : ℤ => Ideal.span {(n : 𝓞 L)}) v
  have nz : q.map (algebraMap ℤ (𝓞 L)) ≠ ⊥ := by
    simp [q, qid, Ideal.map_span, (primeP i).ne_zero]
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count q P nz, eq,
    UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
  apply dvd_mul_right

private lemma flip (i : Idx) :
    ∃ g : AG, signs g = Function.update (1 : Idx → Sgn) i (Multiplicative.ofAdd 1) := by
  classical
  have hp : Fact (pAt i).Prime := ⟨primeP i⟩
  have qm := Int.ideal_span_isMaximal_of_prime (pAt i)
  obtain ⟨P, mP, lp⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) (qid (pAt i))
  have hne : P.inertia AG ≠ ⊥ := by
    intro he; have e := ramEven i P
    rw [← absCard (pAt i) P, he] at e; norm_num at e
  obtain ⟨⟨g, hg⟩, ng⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have outside (j : Idx) (hj : j ≠ i) : g (r j) = r j := by
    by_contra bad
    exact hj ((distinctP (flipPrime (pAt i) P g hg j bad)).symm)
  have inside : g (r i) ≠ r i := fun eq =>
    ng
      (Subtype.ext
        (extRoots
          (fun j => by
            by_cases h : j = i
            · subst j; exact eq
            · exact outside j h)))
  refine ⟨g, ?_⟩; funext j; by_cases h : j = i
  · subst j; simp [signs, inside]
  · rw [Function.update_of_ne h]; exact (fixedIff ..).mpr (outside j h)

private lemma allSigns : Function.Surjective signs := by
  classical
  choose g hg using flip; intro v
  have inR (i : Idx) : Function.update (1 : Idx → Sgn) i (v i) ∈ signs.range := by
    by_cases h : v i = 1
    · rw [h]; exact ⟨1, by ext j; by_cases eq : j = i <;> simp [eq]⟩
    · have val : v i = Multiplicative.ofAdd 1 := by
        have fin : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide +kernel
        exact
          congrArg Multiplicative.ofAdd
            ((fin (v i).toAdd).resolve_left
              (fun e => h (congrArg Multiplicative.ofAdd e)))
      rw [val]; exact ⟨g i, hg i⟩
  have full : ∏ i : Idx, Function.update (1 : Idx → Sgn) i (v i) = v := by
    funext j
    simp [Finset.prod_apply, Function.update_apply]
  exact full ▸ signs.range.prod_mem (fun i _ => inR i)

private noncomputable def absSigns : AG ≃* (Idx → Sgn) :=
  MulEquiv.ofBijective signs ⟨signsInj, allSigns⟩

private local instance genusAbelian : IsAbelianGalois ℚ L := by
  have comm : IsMulCommutative AG := absSigns.isMulCommutative.mpr inferInstance
  exact { }

private lemma sCard : Nat.card Sgn = 2 := by
  change Nat.card (ZMod 2) = 2
  exact Nat.card_zmod _

private lemma absDeg : Module.finrank ℚ L = 64 := by
  rw [← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_congr absSigns.toEquiv).trans (by rw [Nat.card_pi]; simp [Idx])

private lemma baseDeg : Module.finrank ℚ K = 2 := by
  let f : ℚ[X] := X ^ 2 + 30030; have fm : f.Monic := by dsimp [f]; monicity!
  have fd : f.natDegree = 2 := by dsimp [f]; compute_degree!
  have fr : Irreducible f :=
    (irreducible_of_degree_le_three_of_not_isRoot (by rw [fd]; decide) fun x hx => by
      change f.eval x = 0 at hx; simp [f] at hx; nlinarith [sq_nonneg x])
  have root : aeval t f = 0 := by
    simp only [f, map_add, map_pow, aeval_X, map_ofNat, tSq]; norm_num
  rw [adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) t), ←
    minpoly.eq_of_irreducible_of_monic fr root fm, fd]

private local instance genusRelativeAbelian : IsAbelianGalois K L :=
  IsAbelianGalois.tower_top ℚ K L

private lemma relDeg : Module.finrank K L = 32 := by
  have e := Module.finrank_mul_finrank ℚ K L; rw [absDeg, baseDeg] at e; omega

private lemma oneLeft (g : AG) (gt : g t = t) (i : Idx) (h : ∀ j, j ≠ i → g (r j) = r j) :
    g (r i) = r i := by
  classical
  let A := Finset.univ.erase i
  have nz : (∏ j ∈ A, r j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => rnz j
  have fixA : g (∏ j ∈ A, r j) = ∏ j ∈ A, r j := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun j hj => h j (Finset.mem_erase.mp hj).1
  have prod : (∏ j ∈ A, r j) * r i = t := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  rwa [← prod, map_mul, fixA, mul_right_inj' nz] at gt

private noncomputable abbrev forgetK : Gal(L/K) →* AG :=
  K.fixingSubgroup.subtype.comp K.fixingSubgroupEquiv.symm.toMonoidHom

private lemma fixesProduct (g : Gal(L/K)) : forgetK g t = t :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).mp (K.fixingSubgroupEquiv.symm g).prop _
    (mem_adjoin_simple_self ℚ t)

private def omitFirst : (Idx → Sgn) →* (Fin 5 → Sgn)
    where
  toFun f i := f i.succ
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable def relMap :=
  omitFirst.comp (signs.comp forgetK)

private lemma relInj : Function.Injective relMap := by
  apply (injective_iff_map_eq_one relMap).mpr; intro g clean
  have rest (j : Idx) (hj : j ≠ 0) : forgetK g (r j) = r j := by
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    exact (fixedIff _ _).mp (congrFun clean k)
  have all : forgetK g = 1 :=
    extRoots fun j => by
      rcases eq_or_ne j 0 with rfl | hj
      · exact oneLeft (forgetK g) (fixesProduct g) 0 rest
      · exact rest j hj
  apply K.fixingSubgroupEquiv.symm.injective; exact Subtype.ext all

private noncomputable def relativeSigns : Gal(L/K) ≃* (Fin 5 → Sgn) := by
  classical
  letI := Fintype.ofFinite Gal(L/K)
  refine
    MulEquiv.ofBijective relMap
      ((Fintype.bijective_iff_injective_and_card relMap).mpr ⟨relInj, ?_⟩)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, relDeg, Nat.card_pi]
  simp

private lemma primeBelow {T : Type*} [Field T] [NumberField T] (P : Ideal (𝓞 T))
    [P.IsMaximal] : ∃ p : ℕ, p.Prime ∧ P.LiesOver (qid p) := by
  let I := P.under ℤ; have mi : I.IsMaximal := inferInstance
  have nz : I ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int I
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal I; change I = Ideal.span { a } at ha
  have an : a ≠ 0 := by intro e; apply nz; simp [ha, e]
  have pr : Prime a := by rw [← Ideal.span_singleton_prime an, ← ha]; infer_instance
  refine ⟨a.natAbs, Int.prime_iff_natAbs_prime.mp pr, ⟨?_⟩⟩
  change Ideal.span {(a.natAbs : ℤ)} = I; rw [ha, Ideal.span_singleton_eq_span_singleton]
  exact a.associated_natAbs.symm

-- Relative inertia fixes the product. At most one radical can move, so none moves.
private lemma relUnram (P : Ideal (𝓞 L)) [P.IsMaximal] : P.ramificationIdx (𝓞 K) = 1 := by
  classical
  rw [← inertiaCard P, Subgroup.card_eq_one]; apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  obtain ⟨p, pp, lp⟩ := primeBelow P; let pf : Fact p.Prime := ⟨pp⟩
  have hi : forgetK g ∈ P.inertia AG := by intro x; exact (Ideal.mem_inertia.mp hg) x
  have eq : forgetK g = 1 := by
    apply extRoots; intro i; change forgetK g (r i) = r i; by_contra mv
    have pi := flipPrime p P _ hi i mv
    apply mv; apply oneLeft _ (fixesProduct g) i; intro j nj; by_contra mvj
    exact nj (distinctP ((flipPrime p P _ hi j mvj).symm.trans pi))
  apply K.fixingSubgroupEquiv.symm.injective; exact Subtype.ext eq

private lemma infUnram : IsUnramifiedAtInfinitePlaces K L := by
  constructor; intro w; apply InfinitePlace.isUnramified_iff.mpr; right
  apply InfinitePlace.not_isReal_iff_isComplex.mp; intro hr
  let f := InfinitePlace.embedding_of_isReal hr
  let u : K := ⟨t, mem_adjoin_simple_self ℚ t⟩
  have ut : u ^ 2 = (-30030 : K) := Subtype.ext tSq; have h := congrArg f ut
  simp only [map_pow, map_neg, map_ofNat] at h; nlinarith [sq_nonneg (f u)]

private lemma absInertiaCard {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    (P : Ideal (𝓞 M)) [P.IsMaximal] :
    Nat.card (P.inertia Gal(M/ℚ)) = P.ramificationIdx ℤ := by
  let q := P.under ℤ; have qm : q.IsMaximal := inferInstance
  have := IsGaloisGroup.of_isFractionRing Gal(M/ℚ) ℤ (𝓞 M) ℚ M
  exact
    (Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/ℚ)) q P).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx q P Gal(M/ℚ))

-- Killing every finite inertia group leaves an everywhere-unramified field over the rationals.
private lemma inertiaGenerate {M : Type*} [Field M] [NumberField M] [IsAbelianGalois ℚ M]
    (H : Subgroup Gal(M/ℚ))
    (hH : ∀ (P : Ideal (𝓞 M)) [P.IsMaximal], P.inertia Gal(M/ℚ) ≤ H) : H = ⊤ := by
  classical
  let F := fixedField H; have fg := IsAbelianGalois.tower_top ℚ F M
  have dim : finrank ℚ F = 1 := by
    by_contra ne
    obtain ⟨q, mq, bad⟩ := NumberField.exists_not_isUnramifiedAt_int (𝒪 := 𝓞 F) ne
    obtain ⟨P, mP, hP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) q
    let G := Gal(M/ℚ)
    let V : P.inertia G → P.inertia Gal(M/F) := fun g =>
      by
      let c : F.fixingSubgroup :=
        ⟨g.val, by
          change g.val ∈ (fixedField H).fixingSubgroup
          rw [fixingSubgroup_fixedField]; exact hH P g.prop⟩
      exact ⟨F.fixingSubgroupEquiv c, fun x => g.prop x⟩
    have vi : Function.Injective V := by
      intro g h e; apply Subtype.ext
      apply AlgEquiv.ext; intro x
      exact congrArg (fun a : P.inertia Gal(M/F) => a.val x) e
    have bd := Nat.card_le_card_of_injective V vi
    rw [absInertiaCard, inertiaCard, Ideal.ramificationIdx_tower (R := ℤ) q P] at bd
    have pos := Ideal.ramificationIdx_pos (𝓞 F) P
    have pq := Ideal.ramificationIdx_pos ℤ q; apply bad
    apply Ideal.ramificationIdx_eq_one_iff.mp; nlinarith
  have card := finrank_fixedField_eq_card H
  have mult := Module.finrank_mul_finrank ℚ F M; rw [dim, one_mul] at mult
  apply Subgroup.eq_top_of_card_eq; rw [← card, IsGalois.card_aut_eq_finrank]; exact mult

private lemma inertiaBound (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 L)) [P.IsMaximal]
    [P.LiesOver (qid p)] :
    (P.ramificationIdx ℤ ≤ 2) ∧ ((∀ i, p ≠ pAt i) → P.ramificationIdx ℤ = 1) := by
  rw [← absCard p P]; by_cases ex : ∃ i, p = pAt i
  · obtain ⟨i, hi⟩ := ex
    have inj : Function.Injective (fun g : P.inertia AG => signs g.val i) := by
      intro g h e; apply Subtype.ext; apply signsInj; funext j; by_cases eq : j = i
      · subst j; exact e
      · have fj (a : P.inertia AG) : signs a.val j = 1 := by
          apply (fixedIff ..).mpr
          by_contra mv; exact eq (distinctP ((flipPrime p P _ a.prop j mv).symm.trans hi))
        rw [fj, fj]
    exact
      ⟨(Nat.card_le_card_of_injective _ inj).trans_eq sCard, fun no =>
        False.elim (no i hi)⟩
  · have eq : P.inertia AG = ⊥ :=
      (Subgroup.eq_bot_iff_forall _).mpr fun g hg =>
        extRoots fun i => by by_contra mv; exact ex ⟨i, flipPrime p P g hg i mv⟩
    have h := Subgroup.card_eq_one.mpr eq; exact ⟨h.le.trans (by decide), fun _ => h⟩

open scoped IsMulCommutative in
private lemma maximal {M : Type} [Field M] [NumberField M] [Algebra L M]
    [IsScalarTower ℚ L M] [IsAbelianGalois ℚ M]
    (ur : ∀ (Q : Ideal (𝓞 M)) [Q.IsMaximal], Q.ramificationIdx (𝓞 L) = 1) :
    Module.finrank L M = 1 := by
  classical
  let G := Gal(M/ℚ); let := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 M) ℚ M
  have bound (P : Ideal (𝓞 M)) [P.IsMaximal] (p : ℕ) [Fact p.Prime] [P.LiesOver (qid p)] :
    Nat.card (P.inertia G) ≤ 2 ∧ ((∀ i, p ≠ pAt i) → Nat.card (P.inertia G) = 1) := by
    let q := P.under (𝓞 L)
    have lp : q.LiesOver (qid p) := Ideal.LiesOver.tower_bot P q _
    rw [absInertiaCard, Ideal.ramificationIdx_tower (R := ℤ) q P, ur P, mul_one]
    exact inertiaBound p q
  have primes (i : Idx) : ∃ P : Ideal (𝓞 M), P.IsMaximal ∧ P.LiesOver (qid (pAt i)) := by
    have pf : Fact (pAt i).Prime := ⟨primeP i⟩
    have qm := Int.ideal_span_isMaximal_of_prime (pAt i)
    exact Ideal.exists_maximal_ideal_liesOver_of_isIntegral (qid (pAt i))
  choose P mp lp using primes; let I (i : Idx) := (P i).inertia G
  let u : ((i : Idx) → I i) →* G :=
    { toFun v := ∏ i : Idx, (v i).val, map_one' := by simp,
      map_mul' a b := by simp [Finset.prod_mul_distrib] }
  have inc (i) : I i ≤ u.range := by
    intro a ha; let v (j : Idx) : I j := if h : j = i then ⟨a, h ▸ ha⟩ else 1
    refine ⟨v, ?_⟩; change ∏ j : Idx, (v j).val = a; rw [Finset.prod_eq_single i]
    · simp [v]
    · intro j _ hj; simp [v, hj]
    · simp
  have all : u.range = ⊤ := by
    apply inertiaGenerate; intro Q mQ; obtain ⟨p, pr, lq⟩ := primeBelow Q
    have pf : Fact p.Prime := ⟨pr⟩
    by_cases ex : ∃ i, p = pAt i
    · obtain ⟨i, rfl⟩ := ex; have pi := mp i
      have eq : (P i).under ℤ = Q.under ℤ := (lp i).over.symm.trans lq.over
      obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 M) G (P i) Q eq
      rw [hg, Ideal.inertia_smul]; convert inc i using 1; ext a
      simp [I, MulAut.conj_apply]; rfl
    · rw [Subgroup.card_eq_one.mp ((bound Q p).2 (by simpa using ex))]; exact bot_le
  have lower := Nat.card_le_card_of_surjective u (MonoidHom.range_eq_top.mp all)
  rw [Nat.card_pi, IsGalois.card_aut_eq_finrank] at lower
  have upper : ∏ i : Idx, Nat.card (I i) ≤ ∏ _ : Idx, 2 :=
    Finset.prod_le_prod fun i _ => by
      have pf : Fact (pAt i).Prime := ⟨primeP i⟩
      exact (bound (P i) (pAt i)).1
  have b := lower.trans upper; norm_num [Idx] at b
  have m := Module.finrank_mul_finrank ℚ L M; rw [absDeg] at m
  have := Module.finrank_pos (R := L) (M := M); omega

/-- **A degree-32 unramified genus field over the quadratic field of radicand −30030.**
Take square roots of the six signed radicands 2, −3, 5, −7, −11 and 13 in an algebraic
closure of the rationals. Their product generates the imaginary quadratic base field. Their
compositum has absolute degree 64, and its group over the base is elementary abelian of
order 32. It is unramified at every prime, including the prime above two, and embeds over
the base into its Hilbert class field. It has no proper finite overfield that is abelian
over the rationals and unramified over the compositum.

Source: J. S. Milne, [*Class Field
Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), V, Remark 3.22, p. 163, gives
this base field as an example of an infinite class field tower. The explicit finite
unramified layer and its generators are derived here.
-/
public theorem minus_30030_unramified_elementary_layer_of_degree_thirty_two :
    ∃ s : Fin 6 → AlgebraicClosure ℚ,
      (∀ i, s i ^ 2 = (![2, -3, 5, -7, -11, 13] i : ℤ)) ∧
        let A := IntermediateField.adjoin ℚ (Set.range s)
        let v (i : Fin 6) : A := ⟨s i, subset_adjoin _ _ (Set.mem_range_self i)⟩
        let u := ∏ i : Fin 6, v i
        let F := ℚ⟮u⟯
        u ^ 2 = (-30030 : A) ∧
          Module.finrank ℚ F = 2 ∧
            Module.finrank ℚ A = 64 ∧
              Module.finrank F A = 32 ∧
                Nonempty (Gal(A/F) ≃* (Fin 5 → Multiplicative (ZMod 2))) ∧
                  (∀ (P : Ideal (𝓞 A)) [P.IsMaximal], P.ramificationIdx (𝓞 F) = 1) ∧
                    IsUnramifiedAtInfinitePlaces F A ∧
                      (∀ (M : Type) [Field M] [NumberField M] [Algebra A M]
                          [IsScalarTower ℚ A M] [IsAbelianGalois ℚ M],
                          (∀ (Q : Ideal (𝓞 M)) [Q.IsMaximal],
                              Q.ramificationIdx (𝓞 A) = 1) →
                            Module.finrank A M = 1) ∧
                        ∀ (H : Type) [Field H] [NumberField H] [Algebra F H]
                          [NumberField F],
                          IsHilbertClassField F H → Nonempty (A →ₐ[F] H) := by
  refine ⟨rad, sqRad, ?_⟩
  refine
    ⟨tSq, baseDeg, absDeg, relDeg, ⟨relativeSigns⟩, relUnram, infUnram, fun _ _ _ _ _ _ =>
      maximal, ?_⟩
  intro H _ _ _ _ hc
  refine hc.maximal L inferInstance genusRelativeAbelian (fun p => ?_) infUnram
  rw [Algebra.isUnramifiedIn_iff_forall_of_isDedekindDomain]; intro Q mQ _
  exact Ideal.ramificationIdx_eq_one_iff.mp (relUnram Q)


end NumberField
