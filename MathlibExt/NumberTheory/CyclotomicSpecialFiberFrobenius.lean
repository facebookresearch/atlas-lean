/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# The Frobenius fibers of a ramified cyclotomic integer ring

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 6.
-/

namespace NumberField
open Polynomial Finset Module IsCyclotomicExtension _root_.Ideal
open scoped NumberField
private abbrev T (p e : ℕ) :=
  AdjoinRoot ((X : (ZMod p)[X]) ^ e)

private noncomputable abbrev tvar (p e : ℕ) : T p e :=
  AdjoinRoot.root _

private noncomputable abbrev scalar (p e : ℕ) :=
  algebraMap (ZMod p) (T p e)

variable {p : ℕ} [Fact p.Prime]

private noncomputable def tbasis (e : ℕ) : Basis (Fin e) (ZMod p) (T p e) :=
  let pb := AdjoinRoot.powerBasis' (monic_X_pow (R := ZMod p) e)
  pb.basis.reindex
    (finCongr (show pb.dim = e by rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow]))

private lemma tbval {e : ℕ} (i : Fin e) : tbasis (p := p) e i = (tvar p e) ^ i.val := by
  simp [tbasis, Basis.reindex_apply, PowerBasis.basis_eq_pow, tvar]

private lemma vanish {e n : ℕ} (h : e ≤ n) : tvar p e ^ n = 0 := by
  have z : tvar p e ^ e = 0 := by
    simpa [tvar] using (AdjoinRoot.eval₂_root ((X : (ZMod p)[X]) ^ e))
  exact pow_eq_zero_of_le h z

private lemma fiberRing {K : Type*} [Field K] [NumberField K] (k : ℕ)
    [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] {ζ : K}
    (z : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    let e := (p ^ (k + 1)).totient
    let I := Ideal.span {(p : 𝓞 K)}
    ∃ E : T p e ≃+* (𝓞 K ⧸ I), E (tvar p e) = Ideal.Quotient.mk I (z.toInteger - 1) := by
  classical
  intro e I; let Q := 𝓞 K ⧸ I; let π := Ideal.Quotient.mk I; let v := π (z.toInteger - 1)
  have hp := (Fact.out : p.Prime)
  have ep : 0 < e := Nat.totient_pos.mpr (pow_pos hp.pos _)
  have rk : finrank ℤ (𝓞 K) = e :=
    (RingOfIntegers.rank K).trans
      (IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat (pow_pos hp.pos _)))
  have qcard : Nat.card Q = p ^ e := by
    rw [← I.absNorm_eq_natCard, absNorm_span_natCast, rk]
  have nu : (p : 𝓞 K) ∈ nonunits (𝓞 K) := by
    intro h
    have eq : I = ⊤ := Ideal.span_singleton_eq_top.mpr h
    have a := Ideal.absNorm_span_natCast (S := 𝓞 K) p; change I.absNorm = _ at a
    rw [eq, Ideal.absNorm_top, rk] at a
    exact (ne_of_gt (one_lt_pow' hp.one_lt ep.ne')) a.symm
  let _cyclotomicMomentChar : CharP Q p := CharP.quotient _ _ nu
  have zero : v ^ e = 0 := by
    change (π (z.toInteger - 1)) ^ e = 0; rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have eq := IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow p k z
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_pow,
      IsCyclotomicExtension.finrank (n := p ^ (k + 1)) K
        (cyclotomic.irreducible_rat (pow_pos hp.pos _))] at eq
    change _ ∈ Ideal.span {(p : 𝓞 K)}; rw [eq]; exact Ideal.subset_span rfl
  let c := ZMod.castHom (dvd_refl p) Q
  let f : T p e →+* Q := AdjoinRoot.lift c v (by simp [zero])
  have root : f (tvar p e) = v := AdjoinRoot.lift_root _
  have sur : Function.Surjective f := by
    intro x; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x; change π x ∈ f.range
    have hgen : π z.toInteger ∈ f.range := by
      have r := f.range.add_mem (show v ∈ f.range from ⟨_, root⟩) f.range.one_mem
      change π (z.toInteger - 1) + 1 ∈ _ at r
      simpa only [map_sub, map_one, sub_add_cancel] using r
    have top : x ∈ Algebra.adjoin ℤ ({ z.toInteger } : Set (𝓞 K)) := by
      rw [← z.integralPowerBasis_gen, z.integralPowerBasis.adjoin_gen_eq_top]
      exact trivial
    apply Algebra.adjoin_induction (p := fun x _ => π x ∈ f.range) _ _ _ _ top
    · rintro u rfl; exact hgen
    · intro a; change π (a : 𝓞 K) ∈ _; rw [map_intCast]
      exact ⟨(a : T p e), map_intCast f a⟩
    · intro x y _ _ a b; rw [map_add]; exact f.range.add_mem a b
    · intro x y _ _ a b; rw [map_mul]; exact f.range.mul_mem a b
  let coords := (tbasis (p := p) e).equivFun.toEquiv
  let _cyclotomicMomentFiniteModel : Finite (T p e) := Finite.of_equiv _ coords.symm
  have card : Nat.card (T p e) = p ^ e := by
    rw [Nat.card_congr coords, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  exact
    ⟨RingEquiv.ofBijective f
        ((Nat.bijective_iff_surjective_and_card f).mpr ⟨sur, card.trans qcard.symm⟩),
      root⟩

private noncomputable abbrev polys {e m : ℕ} (q : ℕ) (a : Fin m → ZMod p) : T p e :=
  ∑ i, scalar p e (a i) * tvar p e ^ (i.val * q)

private lemma coordSum {e m q : ℕ} (qp : 0 < q) (bounds : ∀ i : Fin m, i.val * q < e)
    (a : Fin m → ZMod p) (s : Fin m) :
    (tbasis e).equivFun (polys (e := e) q a) ⟨s.val * q, bounds s⟩ = a s := by
  classical
  let j (i : Fin m) : Fin e := ⟨i.val * q, bounds i⟩
  have f (i : Fin m) : scalar p e (a i) * tvar p e ^ (i.val * q) = a i • tbasis e (j i) :=
    by rw [tbval, Algebra.smul_def]
  simp only [polys, f, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply,
    Basis.equivFun_self, smul_eq_mul]
  rw [Finset.sum_eq_single s]
  · simp [j]
  · intro b _ ne
    rw [ite_eq_right
        (by
          intro he; apply ne; apply Fin.ext
          exact Nat.eq_of_mul_eq_mul_right qp (congrArg Fin.val he)),
      mul_zero]
  · simp

private lemma model (e j : ℕ) (ep : 0 < e) :
    let q := p ^ j
    let d := (e - 1) / q + 1
    let F (x : T p e) := x ^ q
    Function.Injective (polys (p := p) (e := e) (m := d) q) ∧
      Set.range F = Set.range (polys (p := p) (e := e) (m := d) q) ∧
        (∀ x, F x = 0 ↔ tvar p e ^ d ∣ x) ∧
          (∀ x, Nat.card { y // F y = F x } = p ^ (e - d)) ∧
            Nat.card (Set.range F) = p ^ d ∧
              Nat.card { y : Set.range F // IsUnit y.val } = (p - 1) * p ^ (d - 1) := by
  classical
  intro q d F; have qp : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  have dp : 0 < d := Nat.succ_pos _
  have de : d ≤ e := by have := Nat.div_le_self (e - 1) q; dsimp [d]; omega
  have lt (i : ℕ) : i < d ↔ i * q < e := by
    change i < (e - 1) / q + 1 ↔ _
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le qp]; omega
  let lo : Fin d → Fin e := Fin.castLE de; let B := tbasis (p := p) e
  let g := polys (p := p) (e := e) (m := d) q
  let _cyclotomicTruncatedNonempty : Nonempty (Fin e) := ⟨⟨0, ep⟩⟩
  let _cyclotomicTruncatedNontrivial : Nontrivial (T p e) := B.equivFun.toEquiv.nontrivial
  let _cyclotomicTruncatedChar : CharP (T p e) p :=
    charP_of_injective_algebraMap (R := ZMod p) (A := T p e)
      (algebraMap (ZMod p) (T p e)).injective p
  have inj : Function.Injective g := by
    intro a b eq; funext i
    let h := congrArg (fun x : T p e => B.equivFun x ⟨i.val * q, (lt _).mp i.isLt⟩) eq
    simpa only [B, g, coordSum qp (fun i => (lt _).mp i.isLt)] using h
  have full (x : T p e) :
    x = ∑ i : Fin e, scalar p e (B.equivFun x i) * tvar p e ^ i.val := by
    conv_lhs => rw [← B.sum_repr x]
    simp only [B, tbval, Algebra.smul_def, Basis.equivFun_apply, scalar]
  have form (x : T p e) : F x = g (fun i => B.equivFun x (lo i)) := by
    change iterateFrobenius (T p e) p j x = _; conv_lhs => rw [full x, map_sum]
    unfold g polys
    symm
    apply
      Finset.sum_of_injOn lo (Fin.castLE_injective _).injOn (fun _ _ => mem_univ _) _ _
    · intro i _ notin
      have high : d ≤ i.val := by
        by_contra h
        exact notin ⟨⟨i.val, by omega⟩, mem_univ _, Fin.ext rfl⟩
      have zero :=
        vanish (p := p) (e := e) (n := i.val * q)
          (by by_contra hh; have := (lt i.val).mpr (by omega); omega)
      rw [iterateFrobenius_def, mul_pow, ← pow_mul, zero, mul_zero]
    · intro i _
      rw [iterateFrobenius_def, mul_pow, ← map_pow, ZMod.pow_card_pow, ← pow_mul]; rfl
  have ran : Set.range F = Set.range g := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, (form x).symm⟩
    · rintro ⟨a, rfl⟩; let v (i : Fin e) := if h : i.val < d then a ⟨i.val, h⟩ else 0
      refine ⟨B.equivFun.symm v, ?_⟩; rw [form]; apply congrArg g; funext i
      rw [LinearEquiv.apply_symm_apply]; exact dite_eq_left i.isLt
  have ker (x : T p e) : F x = 0 ↔ tvar p e ^ d ∣ x := by
    constructor
    · intro h; have zero : g (fun _ => 0) = 0 := by simp [g, polys]
      have low := inj ((form x).symm.trans (h.trans zero.symm)); conv_rhs => rw [full x]
      apply Finset.dvd_sum; intro i _; by_cases il : i.val < d
      · have c := congrFun low ⟨i.val, il⟩; change B.equivFun x i = 0 at c; simp [c]
      · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : d ≤ i.val)) _
    · rintro ⟨y, rfl⟩; change (tvar p e ^ d * y) ^ q = 0
      rw [mul_pow, ← pow_mul,
        vanish (by by_contra h; have := (lt d).mpr (by omega); omega), zero_mul]
  have cardR : Nat.card (Set.range F) = p ^ d := by
    rw [ran, Nat.card_congr (Equiv.ofInjective g inj).symm, Nat.card_fun, Nat.card_zmod,
      Nat.card_fin]
  have fiber (x : T p e) : Nat.card { y // F y = F x } = p ^ (e - d) := by
    let f := (iterateFrobenius (T p e) p j).toAddMonoidHom
    have eq := AddSubgroup.card_ker_mul_card_range f
    change Nat.card f.ker * Nat.card (Set.range F) = _ at eq
    rw [cardR, Nat.card_congr B.equivFun.toEquiv, Nat.card_fun, Nat.card_fin,
      Nat.card_zmod] at eq
    apply (Nat.card_congr (f.fiberEquivKer x)).trans
    apply Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos d)
    rw [eq, ← pow_add, Nat.sub_add_cancel de]
  refine ⟨inj, ran, ker, fiber, cardR, ?_⟩
  let z : Fin d := ⟨0, dp⟩; let f := fun a : Fin d → ZMod p => g a
  have unit (a : Fin d → ZMod p) : IsUnit (f a) ↔ a z ≠ 0 := by
    let y := ∑ i ∈ univ.erase z, scalar p e (a i) * tvar p e ^ (i.val * q)
    have split : f a = y + scalar p e (a z) := by
      change (∑ i, _) = _
      rw [← Finset.sum_erase_add _ _ (mem_univ z)]; simp [y, z]
    have dv : tvar p e ∣ y := by
      apply dvd_sum; intro i hi
      have nz : i.val ≠ 0 := by intro eq; exact (mem_erase.mp hi).1 (Fin.ext eq)
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (mul_ne_zero nz qp.ne')) _
    obtain ⟨b, hb⟩ := dv
    have nil : IsNilpotent y := ⟨e, by rw [hb, mul_pow, vanish le_rfl, zero_mul]⟩
    constructor
    · intro h az; rw [split, az, map_zero, add_zero] at h; exact nil.not_isUnit h
    · intro a0; rw [split]
      exact
        nil.isUnit_add_right_of_commute ((isUnit_iff_ne_zero.mpr a0).map (scalar p e))
          (Commute.all ..)
  let iso := Equiv.ofInjective f inj
  have eu :=
    Equiv.subtypeEquiv iso (p := fun a => a z ≠ 0) (q := fun y => IsUnit y.val)
      (fun x => (unit x).symm)
  let e₀ := Equiv.piSplitAt z (fun _ => ZMod p); let V := { a : ZMod p // a ≠ 0 }
  let W := { i : Fin d // i ≠ z } → ZMod p
  have ix : Nat.card { i : Fin d // i ≠ z } = d - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = z)]; simp
  have vc : Nat.card V = p - 1 := by
    change Nat.card { a : ZMod p // ¬a = 0 } = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = 0)]; simp
  let ev : { a : Fin d → ZMod p // a z ≠ 0 } ≃ V × W :=
    { toFun := fun a => (⟨a.val z, a.property⟩, (e₀ a.val).2)
      invFun := fun v =>
        ⟨e₀.symm (v.1.val, v.2), by
          simpa [e₀, Equiv.piSplitAt_symm_apply] using v.1.property⟩
      left_inv := fun a => Subtype.ext (e₀.symm_apply_apply a.val)
      right_inv := fun v =>
        by
        have h := e₀.apply_symm_apply (v.1.val, v.2); apply Prod.ext
        · apply Subtype.ext; exact congrArg Prod.fst h
        · change (e₀ (e₀.symm (v.1.val, v.2))).2 = v.2; exact congrArg Prod.snd h }
  rw [ran, ← Nat.card_congr eu, Nat.card_congr ev, Nat.card_prod, vc, Nat.card_fun,
    Nat.card_zmod, ix]

private lemma actual {K : Type*} [Field K] [NumberField K] (k : ℕ)
    [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] {ζ : K}
    (z : IsPrimitiveRoot ζ (p ^ (k + 1))) (j : ℕ) :
    let e := (p ^ (k + 1)).totient
    let q := p ^ j
    let d := (e - 1) / q + 1
    let I := Ideal.span {(p : 𝓞 K)}
    let Q := 𝓞 K ⧸ I
    let t := Ideal.Quotient.mk I (z.toInteger - 1)
    let F (x : Q) := x ^ q
    let S (a : Fin d → ZMod p) := ∑ i, (a i).val * t ^ (i.val * q)
    (∃ E : T p e ≃+* Q, E (tvar p e) = t) ∧
      Function.Injective S ∧
        Set.range F = Set.range S ∧
          (∀ x, F x = 0 ↔ x ∈ Ideal.span {t ^ d}) ∧
            (∀ x, Nat.card { y // F y = F x } = p ^ (e - d)) ∧
              Nat.card (Set.range F) = p ^ d ∧
                Nat.card { y : Set.range F // IsUnit y.val } = (p - 1) * p ^ (d - 1) := by
  classical
  intro e q d I Q t F S; obtain ⟨E, root⟩ := fiberRing k z
  obtain ⟨inj, ran, ker, size, count, units⟩ :=
    model (p := p) e j (Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _))
  let f (x : T p e) := x ^ q; let g := polys (p := p) (e := e) (m := d) q
  have es (a : Fin d → ZMod p) : E (g a) = S a := by
    change E (∑ i, _) = ∑ i, _
    rw [map_sum]; apply Fintype.sum_congr; intro i; rw [map_mul, map_pow, root]; congr 1
    rw [← ZMod.natCast_zmod_val (a i), map_natCast, map_natCast, ZMod.natCast_zmod_val]
  have powe (x : T p e) : E (f x) = F (E x) := map_pow ..
  have rr (x : T p e) : x ∈ Set.range f ↔ E x ∈ Set.range F := by
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨E a, (powe a).symm⟩
    · rintro ⟨a, eq⟩; refine ⟨E.symm a, E.injective ?_⟩; rw [powe, E.apply_symm_apply, eq]
  let er := Equiv.subtypeEquiv E.toEquiv rr
  refine
    ⟨⟨E, root⟩, fun a b eq => inj (E.injective ((es a).trans (eq.trans (es b).symm))), ?_,
      ?_, ?_, (Nat.card_congr er.symm).trans count, ?_⟩
  · ext x; obtain ⟨y, rfl⟩ := E.surjective x; rw [← rr]; change y ∈ Set.range f ↔ _
    change Set.range f = Set.range g at ran; rw [ran]; constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, (es a).symm⟩
    · rintro ⟨a, eq⟩; exact ⟨a, E.injective ((es a).trans eq)⟩
  · intro x; obtain ⟨y, rfl⟩ := E.surjective x
    rw [← powe, map_eq_zero_iff _ E.injective, Ideal.mem_span_singleton, ←
      show E (tvar p e) = t from root, ← map_pow, ker]
    constructor
    · exact map_dvd E
    · intro h; simpa using map_dvd E.symm h
  · intro x; obtain ⟨y, rfl⟩ := E.surjective x
    have eq :=
      Equiv.subtypeEquiv E.toEquiv (p := fun a => f a = f y) (q := fun a => F a = F (E y))
        (fun a => by
          change f a = f y ↔ F (E a) = F (E y)
          rw [← powe, ← powe, E.injective.eq_iff])
    exact (Nat.card_congr eq.symm).trans (size y)
  · have eq :=
      Equiv.subtypeEquiv er (p := fun x => IsUnit x.val) (q := fun x => IsUnit x.val)
        (fun x => ⟨fun h => h.map E, fun h => by simpa [er] using h.map E.symm⟩)
    exact (Nat.card_congr eq.symm).trans units

/-- **Frobenius fibers in a ramified cyclotomic integer ring.**
Reduce the integers of a prime-power cyclotomic field modulo the rational prime, rather
than modulo the prime ideal above it. The result is a truncated polynomial ring in the
image of the primitive root minus one. The truncation degree is the absolute field degree.
For an iterated Frobenius of exponent q, its image consists uniquely of the sums of the
surviving powers with exponents divisible by q. If d is the ceiling of the field degree
divided by q, its kernel is generated by the d-th power of the variable. The formula also
counts every nonempty fiber, the whole image, and the units in the image. In the ninth
cyclotomic field modulo three, cubing has nine image elements, six of them units, and
eighty-one preimages of each image element.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, the worked prime-power calculation on pp. 96–97 and Lemma 6.10, p. 103. The latter
reduces a p-th power to a scalar at conductor p. The images, kernels, and counts at all
prime-power conductors and for all Frobenius iterates are derived here. -/
public theorem cyclotomic_special_fiber_frobenius_image_kernel_and_fibers {K : Type*}
    [Field K] [NumberField K] (k : ℕ) [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] {ζ : K}
    (z : IsPrimitiveRoot ζ (p ^ (k + 1))) (j : ℕ) :
    let e := (p ^ (k + 1)).totient
    let q := p ^ j
    let d := (e - 1) / q + 1
    let I := Ideal.span {(p : 𝓞 K)}
    let Q := 𝓞 K ⧸ I
    let t := Ideal.Quotient.mk I (z.toInteger - 1)
    let F (x : Q) := x ^ q
    let S (a : Fin d → ZMod p) := ∑ i, (a i).val * t ^ (i.val * q)
    (∃ E : AdjoinRoot ((X : (ZMod p)[X]) ^ e) ≃+* Q, E (AdjoinRoot.root _) = t) ∧
      Function.Injective S ∧
        Set.range F = Set.range S ∧
          (∀ x, F x = 0 ↔ x ∈ Ideal.span {t ^ d}) ∧
            (∀ x, Nat.card { y // F y = F x } = p ^ (e - d)) ∧
              Nat.card (Set.range F) = p ^ d ∧
                Nat.card { y : Set.range F // IsUnit y.val } = (p - 1) * p ^ (d - 1) :=
  actual k z j


end NumberField
