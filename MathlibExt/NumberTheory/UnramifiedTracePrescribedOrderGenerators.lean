/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DiscreteValuationRing.MaximalIdealPowQuotientTrace
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Tactic

/-!
# Prescribing traces of integral algebra generators
-/

namespace IsDiscreteValuationRing
open Module Algebra IsLocalRing Finset
open scoped ArithmeticFunction
private lemma fiberKer {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (y : H) (sur : ∃ x, f x = y) : Nat.card { x // f x = y } = Nat.card f.ker := by
  obtain ⟨b, rfl⟩ := sur
  let e : { x // f x = f b } ≃ f.ker :=
    {
      toFun := fun x =>
        ⟨x.val - b, by rw [AddMonoidHom.mem_ker, map_sub, x.property, sub_self]⟩,
      invFun := fun u =>
        ⟨u.val + b, by rw [map_add, show f u.val = 0 from u.property, zero_add]⟩,
      left_inv := fun x => Subtype.ext (sub_add_cancel ..),
      right_inv := fun u => Subtype.ext (add_sub_cancel_right ..) }
  exact Nat.card_congr e

private lemma traceCard {k L : Type*} [Field k] [Field L] [Algebra k L] [Finite k]
    [Finite L] (y : k) :
    Nat.card { x : L // trace k L x = y } = Nat.card k ^ (finrank k L - 1) := by
  let t := (trace k L).toAddMonoidHom
  have sur : Function.Surjective t := trace_surjective k L
  change Nat.card { x // t x = y } = _; rw [fiberKer t y (sur y)]
  have c := AddSubgroup.card_ker_mul_card_of_surjective (f := t) sur
  rw [Module.natCard_eq_pow_finrank (K := k) (V := L)] at c
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := k))
  rw [c, ← pow_succ, Nat.sub_add_cancel (finrank_pos (R := k) (M := L))]

private noncomputable abbrev deg {k L : Type*} [Field k] [Field L] [Algebra k L]
    (x : L) :=
  finrank k (IntermediateField.adjoin k { x })

private lemma subfield {k L : Type*} [Field k] [Field L] [Algebra k L] [Finite k]
    [Finite L] (p d : ℕ) [Fact p.Prime] [CharP k p] (hd : 0 < d) (dv : d ∣ finrank k L) :
    ∃ S : IntermediateField k L, finrank k S = d ∧ ∀ x : L, x ∈ S ↔ deg (k := k) x ∣ d := by
  let _traceCountDegreeNeZero : NeZero d := NeZero.of_pos hd
  let T := FiniteField.Extension k p d
  obtain ⟨a⟩ :=
    FiniteField.nonempty_algHom_of_finrank_dvd (F := k) (K := T) (L := L)
      ((FiniteField.finrank_extension k p d).symm ▸ dv)
  let S := a.fieldRange
  have sd : finrank k S = d :=
    a.equivFieldRange.toLinearEquiv.finrank_eq.symm.trans
      (FiniteField.finrank_extension k p d)
  refine ⟨S, sd, ?_⟩; intro x; let U := IntermediateField.adjoin k { x }
  have xin : x ∈ U := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  constructor
  · intro hx
    have le : U ≤ S :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
    let e := IntermediateField.inclusion le
    exact sd ▸ FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨e⟩
  · intro dv
    obtain ⟨e⟩ :=
      FiniteField.nonempty_algHom_of_finrank_dvd (F := k) (K := U) (L := S) (sd ▸ dv)
    let h := S.val.comp e
    have hx : x ∈ h.fieldRange := by rw [h.fieldRange_of_normal]; exact xin
    obtain ⟨z, hz⟩ := hx; exact hz ▸ (e z).property

open Classical in
private lemma scaledTrace {k L : Type*} [Field k] [Field L] [Algebra k L] [Finite k]
    [Finite L] (p : ℕ) [CharP k p] (t : k) (S : IntermediateField k L) :
    let d := finrank k S
    let f := finrank k L
    Nat.card { x : S // trace k L x.val = t } =
      if p ∣ f / d then (if t = 0 then Nat.card k ^ d else 0) else Nat.card k ^ (d - 1) := by
  classical
  intro d f
  have e : f / d = finrank S L := by
    dsimp [d, f]
    rw [← finrank_mul_finrank k S L, Nat.mul_div_cancel_left _ finrank_pos]
  have tr (x : S) : trace k L x.val = (↑(f / d) : k) * trace k S x := by
    rw [e, ← trace_trace (R := k) (S := S) (T := L)]
    change trace k S (trace S L (algebraMap S L x)) = _; rw [trace_algebraMap]
    simp [← nsmul_eq_mul]
  split_ifs with z tz
  · have c : (↑(f / d) : k) = 0 := (CharP.cast_eq_zero_iff ..).mpr z
    let E : { x : S // trace k L x.val = t } ≃ S :=
      Equiv.subtypeUnivEquiv (fun x => by rw [tr, c, zero_mul, tz])
    rw [Nat.card_congr E, Module.natCard_eq_pow_finrank (K := k)]
  · have c : (↑(f / d) : k) = 0 := (CharP.cast_eq_zero_iff ..).mpr z
    let _traceCountIncompatible : IsEmpty { x : S // trace k L x.val = t } :=
      ⟨fun x => tz (by rw [← x.property, tr, c, zero_mul])⟩
    exact Nat.card_of_isEmpty
  · have c : (↑(f / d) : k) ≠ 0 := fun h => z ((CharP.cast_eq_zero_iff ..).mp h)
    let E :=
      Equiv.subtypeEquivRight (α := S) (p := fun x => trace k L x.val = t) (q := fun x =>
        trace k S x = t / (f / d : ℕ)) (fun x => by rw [tr, eq_div_iff c, mul_comm])
    exact (Nat.card_congr E).trans (traceCard _)

open Classical in
private lemma residueCount {k L : Type*} [Field k] [Field L] [Algebra k L] [Finite k]
    [Finite L] (p : ℕ) [Fact p.Prime] [CharP k p] (t : k) :
    let f := finrank k L
    let q := Nat.card k
    (Nat.card { x : L // IntermediateField.adjoin k { x } = ⊤ ∧ trace k L x = t } : ℤ) =
      ∑ d ∈ f.divisors,
        ArithmeticFunction.moebius (f / d) *
          (if p ∣ f / d then (if t = 0 then (q : ℤ) ^ d else 0) else (q : ℤ) ^ (d - 1)) := by
  classical
  intro f q; let _traceCountFieldFintype := Fintype.ofFinite L
  let T := Finset.univ.filter (fun x : L => trace k L x = t)
  let b (d : ℕ) : ℤ := (T.filter (fun x => deg (k := k) x = d)).card
  let h (d : ℕ) : ℤ :=
    if p ∣ f / d then (if t = 0 then (q : ℤ) ^ d else 0) else (q : ℤ) ^ (d - 1)
  have divs (d : ℕ) (hd : 0 < d) (dv : d ∣ f) : ∑ i ∈ d.divisors, b i = h d := by
    obtain ⟨S, rank, mem⟩ := subfield (k := k) (L := L) p d hd dv
    have cnt := Finset.sum_card_fiberwise_eq_card_filter T d.divisors (deg (k := k))
    simp only [Nat.mem_divisors, hd.ne', ne_eq, not_false_eq_true, and_true] at cnt
    dsimp only [b]; rw [← Nat.cast_sum, cnt]
    let E :
      { x // x ∈ T.filter (fun x => deg (k := k) x ∣ d) } ≃
        { x : S // trace k L x.val = t } :=
      {
        toFun := fun x =>
          ⟨⟨x.val, (mem _).mpr ((Finset.mem_filter.mp x.property).2)⟩,
            (Finset.mem_filter.mp ((Finset.mem_filter.mp x.property).1)).2⟩,
        invFun := fun x =>
          ⟨x.val.val, by simp [T, x.property, (mem _).mp x.val.property]⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Fintype.card_coe, Fintype.card_eq_nat_card, Nat.card_congr E]
    have key := scaledTrace p t S; simp only [rank] at key; rw [key]; dsimp [h, q, f]
    split_ifs <;> push_cast <;> rfl
  have tconv :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (f := b) (g := h) {n | n ∣ f}
          (fun _ _ a b => dvd_trans a b)).mp
      divs f (finrank_pos (R := k) (M := L)) (dvd_refl _)
  have inv : ∑ d ∈ f.divisors, ArithmeticFunction.moebius (f / d) * h d = b f :=
    (Nat.sum_divisorsAntidiagonal' (n := f)
          (fun a d => (ArithmeticFunction.moebius a : ℤ) * h d)).symm.trans
      (by simpa only [Int.cast_id] using tconv)
  have iff (x : L) : IntermediateField.adjoin k { x } = ⊤ ↔ deg (k := k) x = f := by
    have top : finrank k (⊤ : IntermediateField k L) = f :=
      (IntermediateField.topEquiv.toLinearEquiv.finrank_eq)
    rw [← top]
    exact
      ⟨fun e => congrArg (fun S : IntermediateField k L => finrank k S) e, fun e =>
        IntermediateField.eq_of_le_of_finrank_le le_top e.ge⟩
  change _ = ∑ d ∈ f.divisors, ArithmeticFunction.moebius (f / d) * h d; rw [inv]
  change (Nat.card { x : L // _ } : ℤ) = ((T.filter _).card : ℤ); congr 1
  rw [← Fintype.card_coe, Fintype.card_eq_nat_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp [T, iff, and_comm]))

private lemma family {U V : Type*} [Finite U] [Finite V] (f : U → V) (P : V → Prop)
    (Q : U → Prop) (m : ℕ) (h : ∀ y, P y → Nat.card { x : U // f x = y ∧ Q x } = m) :
    Nat.card { x : U // P (f x) ∧ Q x } = m * Nat.card { y : V // P y } := by
  classical
  let T := { y // P y }; let _traceCountFintypeIndex := Fintype.ofFinite T
  let e : { x : U // P (f x) ∧ Q x } ≃ ((y : T) × { x : U // f x = y.val ∧ Q x }) :=
    { toFun := fun x => ⟨⟨f x.val, x.property.1⟩, x.val, rfl, x.property.2⟩,
      invFun := fun z => ⟨z.2.val, z.2.property.1.symm ▸ z.1.property, z.2.property.2⟩,
      left_inv := fun _ => rfl,
      right_inv := by rintro ⟨⟨y, hy⟩, ⟨x, hx, q⟩⟩; change f x = y at hx; subst y; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [h _ (Subtype.property _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_eq_nat_card, mul_comm]
  rfl

private lemma lifts {G H V W : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup V]
    [AddCommGroup W] [Finite G] [Finite H] [Finite V] [Finite W] (a : G →+ V) (t : G →+ H)
    (r : H →+ W) (s : V →+ W) (comm : ∀ x, r (t x) = s (a x))
    (sur : Function.Surjective r) (reach : ∀ y z, s y = r z → ∃ x, a x = y ∧ t x = z)
    (P : V → Prop) (τ : H) :
    ∃ m : ℕ,
      m * (Nat.card V * Nat.card H) = Nat.card G * Nat.card W ∧
        Nat.card { x : G // P (a x) ∧ t x = τ } =
          m * Nat.card { y : V // P y ∧ s y = r τ } := by
  classical
  let Φ := a.prod t; let ker := Nat.card Φ.ker
  have count (y : V) (z : H) (h : s y = r z) :
    Nat.card { x : G // a x = y ∧ t x = z } = ker := by
    obtain ⟨g, h1, h2⟩ := reach y z h
    let e :=
      Equiv.subtypeEquivRight (p := fun x : G => a x = y ∧ t x = z) (q := fun x =>
        Φ x = (y, z))
        (fun x =>
          ⟨fun h => Prod.ext h.1 h.2, fun h =>
            ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩)
    exact (Nat.card_congr e).trans (fiberKer Φ _ ⟨g, Prod.ext h1 h2⟩)
  let Rg := Φ.range
  have im (v : V × H) : v ∈ Rg ↔ r v.2 = s v.1 := by
    constructor
    · rintro ⟨g, rfl⟩; exact comm _
    · intro g; obtain ⟨x, h1, h2⟩ := reach _ _ g.symm; exact ⟨x, Prod.ext h1 h2⟩
  let E : Rg ≃ ((y : V) × { z : H // r z = s y }) :=
    { toFun := fun v => ⟨v.val.1, v.val.2, (im _).mp v.property⟩,
      invFun := fun v => ⟨(v.1, v.2.val), (im _).mpr v.2.property⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let _traceCountResidueFintype := Fintype.ofFinite V
  have rg : Nat.card Rg = Nat.card V * Nat.card r.ker := by
    rw [Nat.card_congr E, Nat.card_sigma]
    simp only [fiberKer r _ (sur _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_eq_nat_card]
    rfl
  have c := AddSubgroup.card_ker_mul_card_range Φ; change ker * Nat.card Rg = _ at c
  rw [rg] at c; have hr := AddSubgroup.card_ker_mul_card_of_surjective sur
  refine ⟨ker, by rw [← c, ← hr]; ring, ?_⟩
  let e :=
    Equiv.subtypeEquivRight (p := fun x => P (a x) ∧ t x = τ) (q := fun x =>
      (P (a x) ∧ s (a x) = r τ) ∧ t x = τ)
      (fun x =>
        ⟨fun z => ⟨⟨z.1, (comm x).symm.trans (congrArg r z.2)⟩, z.2⟩, fun z =>
          ⟨z.1.1, z.2⟩⟩)
  exact
    (Nat.card_congr e).trans
      (family a (fun y => P y ∧ s y = r τ) (fun x => t x = τ) ker
        (fun y hy => count y τ hy.2))

private lemma quotientCard (A : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (n : ℕ) :
    Nat.card (A ⧸ maximalIdeal A ^ n) = Nat.card (ResidueField A) ^ n := by
  let _traceCountInfiniteDVR : Infinite A :=
    not_finite_iff_infinite.mp (fun h => not_isField A (Finite.isField_of_domain A))
  rw [← Ideal.absNorm_eq_natCard, map_pow, Ideal.absNorm_eq_natCard]; rfl

private lemma evalRed {R S k L : Type*} [CommRing R] [CommRing S] [CommRing k]
    [CommRing L] [Algebra R S] [Algebra k L] (a : R →+* k) (b : S →+* L)
    (c : b.comp (algebraMap R S) = (algebraMap k L).comp a) (x : S) (p : Polynomial R) :
    b (Polynomial.aeval x p) = Polynomial.aeval (b x) (p.map a) := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, c]

private lemma algGen {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (y : S) :
    Algebra.adjoin R { y } = ⊤ ↔ Function.Surjective (Polynomial.aeval (R := R) y) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]

private lemma generate {A B k L : Type*} [CommRing A] [CommRing B] [Algebra A B] [Field k]
    [Field L] [Algebra k L] [Finite L] (π : A) (ρ : A →+* k) (r : B →+* L)
    (surA : Function.Surjective ρ) (surB : Function.Surjective r)
    (c : r.comp (algebraMap A B) = (algebraMap k L).comp ρ)
    (ker : RingHom.ker r = Ideal.span {algebraMap A B π})
    (nz : ∀ n : ℕ, 0 < n → (Ideal.span {π ^ n}).map (algebraMap A B) ≤ RingHom.ker r)
    (n : ℕ) (hn : 0 < n) (x : B) :
    let I := Ideal.span {π ^ n}
    let J := I.map (algebraMap A B)
    let q := Ideal.Quotient.mk J
    Algebra.adjoin (A ⧸ I) {q x} = ⊤ ↔ IntermediateField.adjoin k {r x} = ⊤ := by
  classical
  intro I J q; let v := algebraMap A B π
  have j : J = Ideal.span {v ^ n} := by simp [J, I, v, Ideal.map_span]
  have fl : IntermediateField.adjoin k {r x} = ⊤ ↔ Algebra.adjoin k {r x} = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra]
    exact
      ⟨fun h => congrArg IntermediateField.toSubalgebra h, fun h =>
        IntermediateField.toSubalgebra_injective h⟩
  rw [algGen (R := A ⧸ I) (q x), fl, algGen (R := k) (r x)]
  have eq (p : Polynomial A) :
    q (Polynomial.aeval x p) = Polynomial.aeval (q x) (p.map (Ideal.Quotient.mk I)) :=
    evalRed _ _ (by ext a; exact (Ideal.Quotient.algebraMap_quotient_map_quotient a).symm)
      x p
  constructor
  · intro gen y; obtain ⟨b, rfl⟩ := surB y; obtain ⟨t, ht⟩ := gen (q b)
    obtain ⟨p, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective t
    rw [← eq] at ht; have mem := nz n hn (Ideal.Quotient.eq.mp ht)
    exact
      ⟨p.map ρ,
        (evalRed ρ r c x p).symm.trans
          (sub_eq_zero.mp (by simpa only [map_sub] using (RingHom.mem_ker.mp mem)))⟩
  · intro gen
    have approx (j : ℕ) (b : B) : ∃ p : Polynomial A, v ^ j ∣ b - Polynomial.aeval x p := by
      induction j generalizing b with
      | zero => exact ⟨0, by simp⟩
      | succ j ih =>
        obtain ⟨u, hu⟩ := gen (r b)
        obtain ⟨g, rfl⟩ := Polynomial.map_surjective _ surA u; rw [← evalRed ρ r c] at hu
        have mem : b - Polynomial.aeval x g ∈ RingHom.ker r := by
          rw [RingHom.mem_ker, map_sub, hu, sub_self]
        rw [ker, Ideal.mem_span_singleton] at mem
        obtain ⟨z, hz⟩ := mem; obtain ⟨h, t, ht⟩ := ih z
        refine ⟨g + Polynomial.C π * h, t, ?_⟩
        simp only [map_add, map_mul, Polynomial.aeval_C, pow_succ]
        change b - (Polynomial.aeval x g + v * Polynomial.aeval x h) = _
        linear_combination hz + v * ht
    intro y; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hp⟩ := approx n b; refine ⟨p.map (Ideal.Quotient.mk I), ?_⟩; rw [← eq]
    symm; exact Ideal.Quotient.eq.mpr (j ▸ Ideal.mem_span_singleton.mpr hp)

open scoped TensorProduct in
private lemma trMod {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Free A B] (I : Ideal A) (b : B) :
    trace (A ⧸ I) (B ⧸ I.map (algebraMap A B)) (Ideal.Quotient.mk _ b) =
      Ideal.Quotient.mk I (trace A B b) := by
  let S := A ⧸ I; let V := S ⊗[A] B
  let E := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I
  have eq : lmul S V (1 ⊗ₜ[A] b) = (lmul A B b).baseChange S := by
    ext x
    change
      ((1 : S) ⊗ₜ[A] b) * ((1 : S) ⊗ₜ[A] x) = (lmul A B b).baseChange S ((1 : S) ⊗ₜ[A] x)
    rw [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl
  rw [← trace_eq_of_algEquiv E, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
  change LinearMap.trace S V (lmul S V (1 ⊗ₜ[A] b)) = _
  rw [eq, LinearMap.trace_baseChange]; rfl

variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B]
  [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] [Module.Finite A B]
  [Module.Free A B] [IsLocalHom (algebraMap A B)] [Finite (ResidueField A)]
  [Finite (ResidueField B)]

private lemma liftCount (unr : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (π : A) (uniform : Irreducible π) (n : ℕ) (hn : 0 < n) :
    let I := Ideal.span {π ^ n}
    let J := I.map (algebraMap A B)
    let f := finrank (ResidueField A) (ResidueField B)
    let q := Nat.card (ResidueField A)
    ∀ τ : A ⧸ I,
      let t :=
        Ideal.Quotient.factor
          (show I ≤ maximalIdeal A by
            change Ideal.span {π ^ n} ≤ _
            rw [uniform.maximalIdeal_eq, ← Ideal.span_singleton_pow]
            exact Ideal.pow_le_self hn.ne')
          τ
      Nat.card
          { x : B ⧸ J //
            Algebra.adjoin (A ⧸ I) { x } = ⊤ ∧ trace (A ⧸ I) (B ⧸ J) x = τ } =
        q ^ ((n - 1) * (f - 1)) *
          Nat.card
            { y : ResidueField B //
              IntermediateField.adjoin (ResidueField A) { y } = ⊤ ∧
                trace (ResidueField A) (ResidueField B) y = t } := by
  classical
  intro I J f q τ t; let F := ResidueField A; let L := ResidueField B; let U := A ⧸ I
  let V := B ⧸ J; let α := Ideal.Quotient.mk I; let β := Ideal.Quotient.mk J
  let v := algebraMap A B π
  have ei : I = (maximalIdeal A) ^ n := by
    rw [uniform.maximalIdeal_eq, Ideal.span_singleton_pow]
  have ej : J = (maximalIdeal B) ^ n := by change I.map _ = _; rw [ei, Ideal.map_pow, unr]
  have ia : I ≤ maximalIdeal A := ei ▸ Ideal.pow_le_self hn.ne'
  have ib : J ≤ maximalIdeal B := ej ▸ Ideal.pow_le_self hn.ne'
  let r : U →+* F := Ideal.Quotient.factor ia
  let a : V →+* L := Ideal.Quotient.factor ib; let T := trace U V; let s := trace F L
  have tr (b : B) : T (β b) = α (Algebra.intTrace A B b) := by
    rw [Algebra.intTrace_eq_trace]; exact trMod I b
  have eq1 : (maximalIdeal A).map (algebraMap A B) = (maximalIdeal B) ^ 1 := by
    rwa [pow_one]
  have rt (b : B) : residue A (Algebra.intTrace A B b) = s (residue B b) := by
    simpa only [one_nsmul] using
      residue_intTrace_eq_nsmul_trace_residue_of_map_maximalIdeal_eq_pow A B 1 eq1 b
  have comm (x : V) : r (T x) = s (a x) := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [tr]; exact rt _
  have reach (y : L) (z : U) (comp : s y = r z) : ∃ x : V, a x = y ∧ T x = z := by
    obtain ⟨b, rb⟩ := residue_surjective y
    obtain ⟨c, rc⟩ := Ideal.Quotient.mk_surjective z
    have h : c - intTrace A B b ∈ maximalIdeal A := by
      rw [← residue_eq_zero_iff, map_sub, rt, rb, comp, ← rc]; exact sub_self _
    rw [uniform.maximalIdeal_eq, Ideal.mem_span_singleton] at h; obtain ⟨k, hk⟩ := h
    obtain ⟨b', hb'⟩ :=
      intTrace_surjective_of_isUnit_natCast_of_map_maximalIdeal_eq_pow A B 1 (by simp) eq1
        k
    refine ⟨β (b + π • b'), ?_, ?_⟩
    · change residue B (b + π • b') = y
      rw [Algebra.smul_def, map_add, map_mul,
        show residue B (algebraMap A B π) = 0 from
          (residue_eq_zero_iff _).mpr
            (unr ▸
              Ideal.mem_map_of_mem _ (uniform.maximalIdeal_eq ▸ Ideal.subset_span rfl)),
        zero_mul, add_zero, rb]
    · rw [tr, map_add, map_smul, hb', smul_eq_mul, ← hk, add_sub_cancel, rc]
  have ku : Nat.card U = q ^ n := by change Nat.card (A ⧸ I) = _; rw [ei, quotientCard]
  have kv : Nat.card V = (q ^ f) ^ n := by
    change Nat.card (B ⧸ J) = _
    rw [ej, quotientCard, Module.natCard_eq_pow_finrank (K := F) (V := L)]
  let _traceCountFiniteBaseQuot : Finite U :=
    Nat.card_pos_iff.mp (ku ▸ pow_pos (Nat.card_pos (α := F)) _) |>.2
  let _traceCountFiniteExtQuot : Finite V :=
    Nat.card_pos_iff.mp (kv ▸ pow_pos (pow_pos (Nat.card_pos (α := F)) _) _) |>.2
  obtain ⟨m, cnt, ct⟩ :=
    lifts a.toAddMonoidHom T.toAddMonoidHom r.toAddMonoidHom s.toAddMonoidHom comm
      (Ideal.Quotient.factor_surjective ia) reach
      (fun y => IntermediateField.adjoin F { y } = ⊤) τ
  have qq : 0 < q := Nat.card_pos; have fp : 0 < f := finrank_pos
  have mm : m = q ^ ((n - 1) * (f - 1)) := by
    change m * (Nat.card L * Nat.card U) = Nat.card V * q at cnt
    rw [ku, kv, Module.natCard_eq_pow_finrank (K := F) (V := L)] at cnt
    change m * (q ^ f * q ^ n) = (q ^ f) ^ n * q at cnt
    apply Nat.eq_of_mul_eq_mul_right (mul_pos (pow_pos qq f) (pow_pos qq n))
    rw [cnt, ← pow_mul, ← pow_succ, ← pow_add, ← pow_add]; congr 1
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero fp.ne'; rw [hu, hv]
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
  have gen (x : V) : Algebra.adjoin U { x } = ⊤ ↔ IntermediateField.adjoin F {a x} = ⊤ := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply
      generate π (residue A) (residue B) residue_surjective residue_surjective (by rfl) _
        _ n hn b
    · rw [ker_residue, ← unr, uniform.maximalIdeal_eq, Ideal.map_span,
        Set.image_singleton]
    · intro k pos
      rw [ker_residue, ← Ideal.span_singleton_pow, ← uniform.maximalIdeal_eq,
        Ideal.map_pow, unr]
      exact Ideal.pow_le_self pos.ne'
  let E :=
    Equiv.subtypeEquivRight (p := fun x : V => Algebra.adjoin U { x } = ⊤ ∧ T x = τ) (q :=
      fun x : V => IntermediateField.adjoin F {a x} = ⊤ ∧ T x = τ)
      (fun x => and_congr_left' (gen x))
  exact (Nat.card_congr E).trans (mm ▸ ct)

open Classical in
/-- **Integral generators with a prescribed trace.**
Let an unramified extension of local fields have degree f, residue cardinality q downstairs,
and residue characteristic p. At a specified trace modulo the n-th uniformizer power, the
number of generators of the quotient algebra is a Möbius sum times q to the power
(n−1)(f−1). In the sum, a subfield of degree d dividing f contributes q to the power d−1
when p does not divide f/d. Otherwise it contributes q to the power d if the prescribed
trace reduces to zero, and nothing if it does not. With residue cardinality and extension
degree both three, modulo the square of the uniformizer this gives 54 generators at each
trace reducing to zero and 81 at every other trace.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Example 7.54, p. 129, with Proposition 7.50 and Corollary 7.51, pp. 127–128.
The prescribed-trace count is a deduction from the unramified residue-field setting. -/
public theorem unramified_trace_prescribed_order_generators
    (unr : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) (π : A)
    (uniform : Irreducible π) (n p : ℕ) (hn : 0 < n) [Fact p.Prime]
    [CharP (ResidueField A) p] :
    let I := Ideal.span {π ^ n}
    let J := I.map (algebraMap A B)
    let f := finrank (ResidueField A) (ResidueField B)
    let q := Nat.card (ResidueField A)
    ∀ τ : A ⧸ I,
      let t :=
        Ideal.Quotient.factor
          (show I ≤ maximalIdeal A by
            change Ideal.span {π ^ n} ≤ _
            rw [uniform.maximalIdeal_eq, ← Ideal.span_singleton_pow]
            exact Ideal.pow_le_self hn.ne')
          τ
      let count :=
        Nat.card
          { x : B ⧸ J // Algebra.adjoin (A ⧸ I) { x } = ⊤ ∧ trace (A ⧸ I) (B ⧸ J) x = τ }
      ((count : ℤ) =
          (q : ℤ) ^ ((n - 1) * (f - 1)) *
            ∑ d ∈ f.divisors,
              ArithmeticFunction.moebius (f / d) *
                (if p ∣ f / d then (if t = 0 then (q : ℤ) ^ d else 0)
                else (q : ℤ) ^ (d - 1))) ∧
        (p = 3 → q = 3 → f = 3 → n = 2 → count = if t = 0 then 54 else 81) := by
  classical
  intro I J f q τ t c; have h := liftCount unr π uniform n hn τ
  have z := residueCount (k := ResidueField A) (L := ResidueField B) p t
  have e :
    (c : ℤ) =
      (q : ℤ) ^ ((n - 1) * (f - 1)) *
        ∑ d ∈ f.divisors,
          ArithmeticFunction.moebius (f / d) *
            (if p ∣ f / d then (if t = 0 then (q : ℤ) ^ d else 0)
            else (q : ℤ) ^ (d - 1)) := by
    calc
      (c : ℤ) =
          (q : ℤ) ^ ((n - 1) * (f - 1)) *
            (Nat.card
                { y : ResidueField B //
                  IntermediateField.adjoin (ResidueField A) { y } = ⊤ ∧
                    trace (ResidueField A) (ResidueField B) y = t } :
              ℤ) :=
        by exact_mod_cast h
      _ = _ := congrArg (fun i : ℤ => (q : ℤ) ^ ((n - 1) * (f - 1)) * i) z
  refine ⟨e, ?_⟩; intro pc qc fc nc
  rw [pc, qc, fc, nc, show Nat.divisors 3 = { 1, 3 } by decide] at e; split_ifs with eq
  · norm_num [eq, ArithmeticFunction.moebius_apply_prime Nat.prime_three] at e
    exact_mod_cast e
  · norm_num [eq, ArithmeticFunction.moebius_apply_prime Nat.prime_three] at e
    exact_mod_cast e


end IsDiscreteValuationRing
