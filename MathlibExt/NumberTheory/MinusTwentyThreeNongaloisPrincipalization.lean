/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.SmallImaginaryQuadraticClassNumbers
public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import MathlibExt.NumberTheory.NumberField.HilbertClassField
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic

/-!
# Non-Galois radical principalization at discriminant minus twenty-three
-/

namespace NumberField
open Module Polynomial Ideal
open scoped nonZeroDivisors IntermediateField
private lemma cubeIdeal {R : Type*} [CommRing R] (a : R) (ha : a ^ 2 = 3 * a - 8) :
    span ({ 2, a } : Set R) ^ 3 = span { a } := by
  let P := span ({ 2, a } : Set R); have h2 : (2 : R) ∈ P := subset_span (by simp)
  have h : a ∈ P := subset_span (by simp)
  have h8 : (8 : R) ∈ P ^ 3 := by convert Ideal.pow_mem_pow h2 3 using 1; norm_num
  have h3 : a ^ 3 ∈ P ^ 3 := Ideal.pow_mem_pow h 3
  have eq : a ^ 3 + 24 = a := by linear_combination (a + 3) * ha
  apply le_antisymm
  · have he : P = span { 2 } ⊔ span { a } := by rw [← Ideal.span_union]; rfl
    change P ^ 3 ≤ _; rw [he, pow_succ, pow_two]
    simp only [Ideal.sup_mul, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton,
      sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact
      ⟨⟨⟨⟨3 - a, by linear_combination ha⟩, ⟨4, by ring⟩⟩, ⟨4, by ring⟩,
          ⟨2 * a, by ring⟩⟩,
        ⟨⟨4, by ring⟩, ⟨2 * a, by ring⟩⟩, ⟨2 * a, by ring⟩, ⟨a * a, by ring⟩⟩
  · rw [Ideal.span_singleton_le_iff_mem]; change a ∈ P ^ 3
    have k := (P ^ 3).add_mem h3 ((P ^ 3).mul_mem_left 3 h8); convert k using 1
    linear_combination -eq

private lemma eqIdealCube {R : Type*} [CommRing R] [IsDedekindDomain R] {P Q : Ideal R}
    (e : P ^ 3 = Q ^ 3) : P = Q := by
  apply le_antisymm <;> rw [← Ideal.dvd_iff_le]
  · exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := 3) (by decide)).mp
      (dvd_of_eq e.symm)
  · exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := 3) (by decide)).mp (dvd_of_eq e)

variable {K : Type} [Field K] [NumberField K]

private lemma omegaData (rk : finrank ℚ K = 2) (t : K) (ht : t ^ 2 = -23) :
    ∃ w : 𝓞 K,
      (w : K) = (1 + t) / 2 ∧
        w ^ 2 = w - 6 ∧
          (∀ x : 𝓞 K, ∃ m n : ℤ, x = m + n * w) ∧
            ∀ a b : ℤ, Algebra.norm ℤ ((a : 𝓞 K) + b * w) = a ^ 2 + a * b + 6 * b ^ 2 := by
  have sq : Squarefree (-23 : ℤ) := by
    rw [← Int.squarefree_natAbs]
    exact (by decide : Nat.Prime 23).squarefree
  have hr (x : K) : IsIntegral ℤ x ↔ ∃ a b : ℤ, x = a + b * ((1 + t) / 2) := by
    change x ∈ integralClosure ℤ K ↔ _
    simpa using
      mem_integralClosure_iff_of_sq_eq rk (m := -23) (by simpa using ht) sq (by decide) x
  let w : 𝓞 K := ⟨(1 + t) / 2, (hr _).mpr ⟨0, 1, by simp⟩⟩
  have hw : w ^ 2 = w - 6 := by
    apply RingOfIntegers.ext
    change ((1 + t) / 2) ^ 2 = (1 + t) / 2 - 6; linear_combination ht / 4
  let v : Fin 2 → 𝓞 K := ![1, w]
  have rep (x : 𝓞 K) : ∃ a b : ℤ, x = a • v 0 + b • v 1 := by
    obtain ⟨a, b, h⟩ := (hr _).mp x.property; refine ⟨a, b, ?_⟩
    change x = a • (1 : 𝓞 K) + b • w; rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]
    apply RingOfIntegers.ext; push_cast; exact h
  have sp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _
    obtain ⟨a, b, rfl⟩ := rep x
    exact
      add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let B := basisOfTopLeSpanOfCardEqFinrank v sp (by simp [RingOfIntegers.rank, rk])
  have bv (i : Fin 2) : B i = v i := by simp [B]
  refine ⟨w, rfl, hw, ?_, ?_⟩
  · intro x; obtain ⟨a, b, h⟩ := rep x; exact ⟨a, b, by simpa [v, zsmul_eq_mul] using h⟩
  intro a b; let x : 𝓞 K := (a : 𝓞 K) + b * w; have hx : x = a + b * w := rfl
  change Algebra.norm ℤ x = _
  have h0 : x * B 0 = a • B 0 + b • B 1 := by simp [bv, v, hx, zsmul_eq_mul]
  have h1 : x * B 1 = (-6 * b) • B 0 + (a + b) • B 1 := by
    simp only [bv, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zsmul_eq_mul, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_add, hx]
    linear_combination (b : 𝓞 K) * hw
  rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, h0, h1, map_add, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self_apply]
  norm_num; ring

private lemma absSmall (m n : ℤ) (k : ℕ) (hk : k ≤ 3)
    (h : (m ^ 2 + m * n + 6 * n ^ 2).natAbs = k) : n = 0 ∧ m ^ 2 = k := by
  have id : (2 * m + n) ^ 2 + 23 * n ^ 2 = 4 * (m ^ 2 + m * n + 6 * n ^ 2) := by ring
  have nn : 0 ≤ m ^ 2 + m * n + 6 * n ^ 2 := by
    nlinarith [sq_nonneg (2 * m + n), sq_nonneg n]
  have eq : m ^ 2 + m * n + 6 * n ^ 2 = (k : ℤ) := by
    simpa [Int.natCast_natAbs, abs_of_nonneg nn] using
      (congrArg (fun i : ℕ => (i : ℤ)) h).symm.symm
  have z : n = 0 := by
    by_contra ne
    have lim : (k : ℤ) ≤ 3 := by exact_mod_cast hk
    nlinarith [sq_pos_of_ne_zero ne, sq_nonneg (2 * m + n)]
  exact ⟨z, by simpa [z] using eq⟩

private noncomputable abbrev poly (a : K) : K[X] :=
  X ^ 3 - C a

private lemma classData (rk : finrank ℚ K = 2) (t : K) (ht : t ^ 2 = -23) (w : 𝓞 K)
    (hw : w ^ 2 = w - 6) (rep : ∀ x : 𝓞 K, ∃ m n : ℤ, x = m + n * w)
    (norm : ∀ a b : ℤ, Algebra.norm ℤ ((a : 𝓞 K) + b * w) = a ^ 2 + a * b + 6 * b ^ 2) :
    let a := 1 + w
    let P := span ({ 2, a } : Set (𝓞 K))
    P ^ 3 = span { a } ∧
      P.absNorm = 2 ∧
        ¬P.IsPrincipal ∧
          (∃ hp : P ∈ (Ideal (𝓞 K))⁰, Subgroup.zpowers (ClassGroup.mk0 ⟨P, hp⟩) = ⊤) ∧
            Irreducible (poly (a : K)) ∧ ∀ z : K, z ^ 3 = 1 → z = 1 := by
  intro a P
  have cube : P ^ 3 = span { a } := cubeIdeal a (by dsimp [a]; linear_combination hw)
  have na : Algebra.norm ℤ a = 8 := by simpa [a] using norm 1 1
  have i : P.absNorm = 2 := by
    have e := congrArg Ideal.absNorm cube
    rw [map_pow, absNorm_span_singleton, na] at e; norm_num at e
    exact Nat.pow_left_injective (by decide : 3 ≠ 0) e
  have np : ¬P.IsPrincipal := by
    rintro ⟨x, hx⟩
    rw [hx, submodule_span_eq, absNorm_span_singleton] at i; obtain ⟨m, n, hm⟩ := rep x
    rw [hm, norm] at i; have e : m ^ 2 = (2 : ℤ) := (absSmall m n 2 (by decide) i).2
    have z := congrArg (fun a : ℤ => (a : ZMod 4)) e; push_cast at z
    exact (by decide : ∀ a : ZMod 4, a ^ 2 ≠ 2) _ z
  have hp : P ∈ (Ideal (𝓞 K))⁰ :=
    mem_nonZeroDivisors_of_ne_zero (by rintro hz; rw [hz, map_zero] at i; contradiction)
  let c := ClassGroup.mk0 (⟨P, hp⟩ : (Ideal (𝓞 K))⁰)
  have ord : orderOf c = 3 := by
    apply orderOf_eq_prime
    · rw [show c ^ 3 = ClassGroup.mk0 ((⟨P, hp⟩ : (Ideal (𝓞 K))⁰) ^ 3) from
          (map_pow ..).symm,
        ClassGroup.mk0_eq_one_iff]
      change (P ^ 3).IsPrincipal; rw [cube]; exact ⟨a, rfl⟩
    · exact fun e => np ((ClassGroup.mk0_eq_one_iff hp).mp e)
  have gen : Subgroup.zpowers c = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, ord, Nat.card_eq_fintype_card]
    exact (classNumber_eq_three_of_sq_eq_neg_twentyThree rk ht).symm
  refine
    ⟨cube, i, np, ⟨hp, gen⟩,
      irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 3) ?_, ?_⟩
  · intro b h
    let y : 𝓞 K := ⟨b, IsIntegral.of_pow (n := 3) (by decide) (h ▸ a.property)⟩
    have eq : y ^ 3 = a := RingOfIntegers.ext (by exact h); apply np; refine ⟨y, ?_⟩
    change P = span { y }; apply eqIdealCube; rw [cube, Ideal.span_singleton_pow, eq]
  · intro b h
    let y : 𝓞 K := ⟨b, IsIntegral.of_pow (n := 3) (by decide) (h ▸ isIntegral_one)⟩
    have eq : y ^ 3 = 1 := RingOfIntegers.ext h; have e := congrArg (Algebra.norm ℤ) eq
    rw [map_pow, map_one] at e
    have en : Algebra.norm ℤ y = 1 := by
      nlinarith [sq_nonneg (Algebra.norm ℤ y), sq_nonneg (Algebra.norm ℤ y + 1)]
    obtain ⟨m, n, hy⟩ := rep y; rw [hy, norm] at en
    have sz := absSmall m n 1 (by decide) (by rw [en]; decide)
    rw [sz.1, Int.cast_zero, zero_mul, add_zero] at hy
    have em : m = 1 ∨ m = -1 := by have h2 := sz.2; exact sq_eq_one_iff.mp h2
    rcases em with h1 | h1
    · rw [h1, Int.cast_one] at hy; exact congrArg (algebraMap (𝓞 K) K) hy
    · rw [hy, h1] at eq; norm_num at eq

private lemma extend {L : Type} [Field L] [NumberField L] [Algebra K L] (a : 𝓞 K)
    (P : Ideal (𝓞 K)) (hp : P ∈ (Ideal (𝓞 K))⁰) (cube : P ^ 3 = span { a })
    (gen : Subgroup.zpowers (ClassGroup.mk0 ⟨P, hp⟩) = ⊤) (b : 𝓞 L)
    (h : b ^ 3 = algebraMap (𝓞 K) (𝓞 L) a) :
    P.map (algebraMap (𝓞 K) (𝓞 L)) = span { b } ∧
      ∀ I : Ideal (𝓞 K), (I.map (algebraMap (𝓞 K) (𝓞 L))).IsPrincipal := by
  let φ := algebraMap (𝓞 K) (𝓞 L)
  have pb : P.map φ = span { b } :=
    eqIdealCube
      (by
        rw [← Ideal.map_pow, cube, Ideal.map_span, Set.image_singleton,
          Ideal.span_singleton_pow, h])
  let f := ClassGroup.extendedHom (𝓞 K) (𝓞 L)
  have z : f (ClassGroup.mk0 ⟨P, hp⟩) = 1 := by
    rw [ClassGroup.extendedHom_mk0, ClassGroup.mk0_eq_one_iff]
    change (P.map φ).IsPrincipal; rw [pb]; exact ⟨_, rfl⟩
  refine ⟨pb, ?_⟩; intro I; by_cases iz : I = 0
  · subst I; change (Ideal.map _ ⊥).IsPrincipal; rw [Ideal.map_bot]; infer_instance
  · let J : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero iz⟩
    have mem : ClassGroup.mk0 J ∈ Subgroup.zpowers (ClassGroup.mk0 ⟨P, hp⟩) :=
      gen ▸ Subgroup.mem_top _
    obtain ⟨k, hk⟩ := mem
    have e : f (ClassGroup.mk0 J) = 1 := by rw [← hk, map_zpow, z, one_zpow]
    rw [ClassGroup.extendedHom_mk0, ClassGroup.mk0_eq_one_iff] at e; exact e

private lemma splitEven {a : K} (ir : Irreducible (poly a))
    (no : ∀ z : K, z ^ 3 = 1 → z = 1) (E : Type*) [Field E] [Algebra K E]
    (sp : ((poly a).map (algebraMap K E)).Splits) : 2 ∣ finrank K E := by
  classical
  have deg : (poly a).natDegree = 3 := natDegree_X_pow_sub_C a
  have card := Polynomial.card_rootSet_eq_natDegree ir.separable sp; rw [deg] at card
  obtain ⟨x, y, neq⟩ :=
    Fintype.one_lt_card_iff.mp (show 1 < Fintype.card ((poly a).rootSet E) by omega)
  have root (v : (poly a).rootSet E) : v.val ^ 3 = algebraMap K E a := by
    have e := (Polynomial.mem_rootSet.mp v.property).2; simpa [poly, sub_eq_zero] using e
  have an : a ≠ 0 := by
    intro z
    have e := (pow_ne_of_irreducible_X_pow_sub_C ir (dvd_refl 3) (by decide)) (0 : K)
    apply e; simpa using z.symm
  have yn : y.val ≠ 0 := fun h =>
    ((_root_.map_ne_zero (algebraMap K E)).mpr an)
      ((root y).symm.trans (by rw [h]; norm_num))
  let z := x.val / y.val
  have z3 : z ^ 3 = 1 := by
    rw [show z ^ 3 = x.val ^ 3 / y.val ^ 3 from div_pow .., root, root,
      div_self ((_root_.map_ne_zero (algebraMap K E)).mpr an)]
  have zn : z ≠ 1 := fun h => neq (Subtype.ext ((div_eq_one_iff_eq yn).mp h))
  let q : K[X] := X ^ 2 + X + 1
  have eval : (aeval z) q = 0 := by
    simp only [q, map_add, map_pow, aeval_X, map_one]
    apply
      (mul_eq_zero.mp
            (show (z - 1) * (z ^ 2 + z + 1) = 0 by linear_combination z3)).resolve_left
        (sub_ne_zero.mpr zn)
  have qd : q.natDegree = 2 := by dsimp [q]; compute_degree; norm_num
  have qm : q.Monic := by dsimp [q]; monicity; norm_num
  have qi : Irreducible q := by
    rw [qm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    apply Multiset.eq_zero_of_forall_notMem; intro r hr
    have h := (Polynomial.mem_roots qm.ne_zero).mp hr; change q.eval r = 0 at h
    simp only [q, eval_add, eval_pow, eval_X, eval_one] at h
    have e : r ^ 3 = 1 := by linear_combination (r - 1) * h
    rw [no r e] at h; norm_num at h
  have eq := minpoly.eq_of_irreducible_of_monic qi eval qm
  have iz : IsIntegral K z := ⟨q, qm, eval⟩
  rw [← qd, eq, ← IntermediateField.adjoin.finrank iz]
  exact Module.finrank_dvd_finrank_right K K⟮z⟯ E

private lemma permGal {a : K} (ir : Irreducible (poly a))
    (no : ∀ z : K, z ^ 3 = 1 → z = 1) : Nonempty ((poly a).Gal ≃* Equiv.Perm (Fin 3)) := by
  classical
  let f := poly a; let E := f.SplittingField
  have deg : f.natDegree = 3 := natDegree_X_pow_sub_C a
  let _radicalClosureSplits : Fact ((f.map (algebraMap K E)).Splits) :=
    ⟨Polynomial.SplittingField.splits f⟩
  let e :=
    Fintype.equivFinOfCardEq
      ((Polynomial.card_rootSet_eq_natDegree ir.separable
            (Polynomial.SplittingField.splits f)).trans
        deg)
  let g := e.permCongrHom.toMonoidHom.comp (Polynomial.Gal.galActionHom f E)
  have inj : Function.Injective g :=
    e.permCongrHom.injective.comp (Polynomial.Gal.galActionHom_injective f E)
  have ev := splitEven ir no E (Polynomial.SplittingField.splits f)
  have fc := Polynomial.Gal.card_of_separable ir.separable
  have th :=
    Polynomial.Gal.prime_degree_dvd_card ir (show f.natDegree.Prime by rw [deg]; decide)
  rw [deg] at th
  have ncard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have le := Nat.card_le_card_of_injective g inj; rw [ncard] at le
  have pos := Nat.card_pos (α := f.Gal)
  have sz : Nat.card f.Gal = 6 := by
    change 2 ∣ finrank K f.SplittingField at ev
    rw [← fc] at ev; change 2 ∣ Nat.card f.Gal at ev; change 3 ∣ Nat.card f.Gal at th
    change Nat.card f.Gal ≤ 6 at le; omega
  have bi := Fintype.bijective_iff_injective_and_card g
  refine ⟨MulEquiv.ofBijective g (bi.mpr ⟨inj, ?_⟩)⟩
  simpa only [← Nat.card_eq_fintype_card] using sz.trans ncard.symm

/-- **A non-Galois cubic principalization at discriminant minus twenty-three.**
Let the base be a quadratic number field with a chosen square root of −23. Write ω for
half of one plus that root. The prime above two generated by 2 and 1+ω has norm two,
generates the class group of order three, and has cube generated by 1+ω. Adjoining a cube
root of 1+ω principalizes it, and hence every ideal. This cubic is not Galois: its normal
closure has symmetric group on three letters. In a common algebraic closure its intersection
with every abelian Galois extension, in particular the Hilbert class field, is the base.
Neither the class number nor the irreducibility or Galois group of the cubic is assumed.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, Chapter V, radical construction in Remark 3.20, p. 163, and the discriminant and
class number in Exercise 3.14, p. 160. The radical principalization is not the table’s
Hilbert class field generator. -/
public theorem minus_twenty_three_nongalois_principalization (rk : finrank ℚ K = 2)
    (t : K) (ht : t ^ 2 = -23) :
    let Ω := AlgebraicClosure K
    ∃ (w : 𝓞 K) (b : Ω),
      (w : K) = (1 + t) / 2 ∧
        b ^ 3 = algebraMap K Ω ((1 + w : 𝓞 K) : K) ∧
          let P := span ({2, 1 + w} : Set (𝓞 K))
          let L := IntermediateField.adjoin K { b }
          let f : K[X] := X ^ 3 - C ((1 + w : 𝓞 K) : K)
          P ^ 3 = span {1 + w} ∧
            P.absNorm = 2 ∧
              P.IsPrime ∧
                ¬P.IsPrincipal ∧
                  classNumber K = 3 ∧
                    (∃ hp : P ∈ (Ideal (𝓞 K))⁰,
                        Subgroup.zpowers (ClassGroup.mk0 ⟨P, hp⟩) = ⊤) ∧
                      Irreducible f ∧
                        finrank K L = 3 ∧
                          ¬Normal K L ∧
                            Nonempty (f.Gal ≃* Equiv.Perm (Fin 3)) ∧
                              (∃ y : 𝓞 L,
                                  ((y : L) : Ω) = b ∧
                                    P.map (algebraMap (𝓞 K) (𝓞 L)) = span { y }) ∧
                                (∀ I : Ideal (𝓞 K),
                                    (I.map (algebraMap (𝓞 K) (𝓞 L))).IsPrincipal) ∧
                                  ∀ H : IntermediateField K Ω,
                                    IsAbelianGalois K H → L ⊓ H = ⊥ := by
  classical
  intro Ω; obtain ⟨w, ew, hw, rep, norm⟩ := omegaData rk t ht
  obtain ⟨cube, i, np, ⟨hp, gen⟩, ir, no⟩ := classData rk t ht w hw rep norm
  let a := 1 + w; let f := poly (a : K)
  obtain ⟨b, eb⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (a : K)) (by decide : 0 < 3)
  refine ⟨w, b, ew, eb, ?_⟩; intro P L f₀
  have mon : f.Monic := monic_X_pow_sub_C _ (by decide)
  have mp : f = minpoly K b :=
    minpoly.eq_of_irreducible_of_monic ir (by simp [f, poly, eb]) mon
  have ib : IsIntegral K b := Algebra.IsIntegral.isIntegral b
  let _principalizationFinite : FiniteDimensional K L :=
    IntermediateField.adjoin.finiteDimensional ib
  let _principalizationNumberField : NumberField L :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K L }
  have dim : finrank K L = 3 :=
    (IntermediateField.adjoin.finrank ib).trans (mp ▸ natDegree_X_pow_sub_C _)
  let y : L := ⟨b, IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
  have ey : y ^ 3 = algebraMap K L (a : K) := Subtype.ext eb
  have ny : ¬Normal K L := by
    intro h
    have p : f = minpoly K y :=
      minpoly.eq_of_irreducible_of_monic ir (by simp [f, poly, ey]) mon
    have even := splitEven ir no L (by change (f.map _).Splits; rw [p]; exact h.splits y)
    rw [dim] at even; omega
  let z : 𝓞 L := ⟨y, IsIntegral.of_pow (n := 3) (by decide) (ey ▸ a.property.algebraMap)⟩
  have ez : z ^ 3 = algebraMap (𝓞 K) (𝓞 L) a := RingOfIntegers.ext ey
  obtain ⟨ep, all⟩ := extend a P hp cube gen z ez
  refine
    ⟨cube, i, ?_, np, classNumber_eq_three_of_sq_eq_neg_twentyThree rk ht, ⟨hp, gen⟩, ir,
      dim, ny, permGal ir no, ⟨z, rfl, ep⟩, all, ?_⟩
  · apply Ideal.isPrime_of_irreducible_absNorm; change Nat.Prime P.absNorm; rw [i]; decide
  · intro H ab; let S := L ⊓ H
    have dv := IntermediateField.finrank_dvd_of_le_right (show S ≤ L from inf_le_left)
    rw [dim] at dv
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp dv with one | three
    · exact IntermediateField.finrank_eq_one_iff.mp one
    · have eq : S = L :=
        IntermediateField.eq_of_le_of_finrank_le inf_le_left (by rw [dim, three])
      have le : L ≤ H := eq ▸ (show S ≤ H from inf_le_right)
      have g := IsAbelianGalois.of_algHom (IntermediateField.inclusion le)
      let _radicalAbelianIntersection := g; exact False.elim (ny inferInstance)


end NumberField
