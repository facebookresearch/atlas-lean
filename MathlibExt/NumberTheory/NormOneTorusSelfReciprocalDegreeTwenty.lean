/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic

/-!
# Reciprocal factors and binary trace coordinates for a norm-one group
-/

open Polynomial
namespace FiniteField
private abbrev B :=
  ZMod 2

private noncomputable abbrev poly (d : ℕ) : B[X] :=
  X ^ d - 1

private noncomputable def roots {E : Type*} [Field E] [Fintype E] (d : ℕ) : Finset E := by
  classical exact Finset.univ.filter (fun x => x ^ d = 1)

private lemma memRoots {E : Type*} [Field E] [Fintype E] (d : ℕ) (x : E) :
    x ∈ roots d ↔ x ^ d = 1 := by classical simp [roots]

private lemma sizeRoots {E : Type*} [Field E] [Fintype E] (d : ℕ) (hd : 0 < d)
    (dv : d ∣ Fintype.card E - 1) : (roots (E := E) d).card = d := by
  classical
  obtain ⟨g, eq⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have card : Nat.card Eˣ = Fintype.card E - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  rw [card] at eq; have nz : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have ord := orderOf_pow_orderOf_div nz (eq ▸ dv); let z : Eˣ := g ^ (orderOf g / d)
  have prim : IsPrimitiveRoot (z : E) d := by
    rw [← ord]
    exact IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.orderOf _)
  let _binaryReciprocalPositiveLevel : NeZero d := ⟨hd.ne'⟩
  have H := prim.card_rootsOfUnity
  let e : ↥(roots (E := E) d) ≃ rootsOfUnity d E :=
    { toFun := fun x => rootsOfUnity.mkOfPowEq x.val ((memRoots ..).mp x.prop),
      invFun := fun u =>
        ⟨u.val.val, (memRoots ..).mpr ((mem_rootsOfUnity' ..).mp u.prop)⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => Subtype.ext (Units.ext rfl) }
  simpa using (Nat.card_congr e).trans H

private lemma invCriterion {E : Type*} [Field E] {x : E} (hx : x ≠ 0) :
    x ^ 1024 = x⁻¹ ↔ x ^ 1025 = 1 := by
  rw [pow_succ x 1024, ← inv_mul_cancel₀ hx, mul_left_inj' hx]

open Classical in
private lemma degClass {E : Type*} [Field E] [CharP E 2] [Algebra B E] (x : E)
    (h : x ^ 1025 = 1)
    (frobenius : ∀ z : E, ∀ n : ℕ, (minpoly B z).natDegree ∣ n ↔ z ^ (2 ^ n) = z) :
    (minpoly B x).natDegree = if x = 1 then 1 else if x ^ 5 = 1 then 4 else 20 := by
  have nz : x ≠ 0 := by intro eq; rw [eq] at h; norm_num at h
  let u : Eˣ := Units.mk0 x nz
  have o : orderOf u ∣ 1025 := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext h)
  have go (j : ℕ) : (minpoly B x).natDegree ∣ j ↔ orderOf u ∣ 2 ^ j - 1 := by
    rw [frobenius, orderOf_dvd_iff_pow_eq_one, ← Units.val_inj]
    change x ^ (2 ^ j) = x ↔ x ^ (2 ^ j - 1) = 1
    rw [← mul_left_inj' nz (a := x ^ (2 ^ j - 1)) (b := 1), one_mul, ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_pow j 2 (by decide))]
  by_cases one : x = 1
  · subst x; simp only [minpoly.one, ↓reduceIte]; compute_degree!
  by_cases five : x ^ 5 = 1
  · rw [ite_eq_right one, ite_eq_left five]
    have ord : orderOf u = 5 :=
      ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd _
            (orderOf_dvd_iff_pow_eq_one.mpr (Units.ext five))).resolve_left
        (fun e => one (congrArg Units.val (orderOf_eq_one_iff.mp e)))
    have d4 := (go 4).mpr (ord ▸ (by decide : 5 ∣ 2 ^ 4 - 1))
    have n2 : ¬(minpoly B x).natDegree ∣ 2 := fun h =>
      (by decide : ¬5 ∣ 2 ^ 2 - 1) (ord ▸ (go 2).mp h)
    have bound := Nat.le_of_dvd (by decide : 0 < 4) d4
    interval_cases (minpoly B x).natDegree <;> norm_num at *
  · rw [ite_eq_right one, ite_eq_right five]
    have nd : ¬orderOf u ∣ 5 := fun h =>
      five (congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp h))
    have h20 := (go 20).mpr (o.trans (by decide : 1025 ∣ 2 ^ 20 - 1))
    have n10 : ¬(minpoly B x).natDegree ∣ 10 := fun h =>
      nd
        ((Nat.dvd_gcd o ((go 10).mp h)).trans
          (by decide : Nat.gcd 1025 (2 ^ 10 - 1) ∣ 5))
    have n4 : ¬(minpoly B x).natDegree ∣ 4 := fun h =>
      nd ((Nat.dvd_gcd o ((go 4).mp h)).trans (by decide : Nat.gcd 1025 (2 ^ 4 - 1) ∣ 5))
    have bound := Nat.le_of_dvd (by decide : 0 < 20) h20
    interval_cases (minpoly B x).natDegree <;> norm_num at *

private lemma splitT {E : Type*} [Field E] [Fintype E] [Algebra B E]
    (card : Fintype.card E = 2 ^ 20) : ((poly 1025).map (algebraMap B E)).Splits := by
  classical
  let p : E[X] := X ^ 1025 - 1; change ((X ^ 1025 - 1 : B[X]).map _).Splits
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  change p.Splits
  have dg : p.natDegree = 1025 := by dsimp [p]; compute_degree!
  have h : p ≠ 0 := by intro z; simp [z] at dg
  have eq : p.roots.toFinset = roots 1025 := by
    ext x
    simp [Polynomial.mem_roots h, p, IsRoot, memRoots, sub_eq_zero]
  apply splits_iff_card_roots.mpr; apply le_antisymm p.card_roots'
  rw [dg, ← sizeRoots (E := E) 1025 (by decide) (card ▸ (by decide : 1025 ∣ 2 ^ 20 - 1)),
    ← eq]
  exact Multiset.toFinset_card_le _

private lemma imageCount {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (k : ℕ)
    (h : ∀ y ∈ s.image f, (s.filter (fun x => f x = y)).card = k) :
    s.card = (s.image f).card * k := by
  classical
    calc
    s.card = ∑ y ∈ s.image f, (s.filter (fun x => f x = y)).card := by
      symm
      exact
        Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans
          (by
            congr 1
            exact Finset.filter_true_of_mem (fun a ha => Finset.mem_image_of_mem _ ha))
    _ = _ := by simp [Finset.sum_congr rfl h]

private lemma reciprocal {E : Type*} [Field E] [Finite E] [Algebra B E] [CharP E 2]
    (x : E) (hx : x ^ 1025 = 1) : (minpoly B x).reverse = minpoly B x := by
  let p := minpoly B x; have integ := Algebra.IsIntegral.isIntegral (R := B) x
  have mon := minpoly.monic integ
  have nz : x ≠ 0 := by intro z; rw [z] at hx; norm_num at hx
  have inv : x ^ 1024 = x⁻¹ := (invCriterion nz).mpr hx
  let F := FiniteField.frobeniusAlgHom B E
  have it : ∀ j (a : E), F^[j] a = a ^ (2 ^ j) := by
    intro j a
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      change (a ^ (2 ^ j)) ^ (Fintype.card B) = a ^ (2 ^ (j + 1))
      rw [ZMod.card, pow_succ 2 j, pow_mul]
  have van : ∀ j, aeval (F^[j] x) p = 0 := by
    intro j
    induction j with
    | zero => exact minpoly.aeval B x
    | succ j ih => rw [Function.iterate_succ_apply', aeval_algHom_apply, ih, map_zero]
  have y : aeval x⁻¹ p = 0 := inv ▸ (it 10 x ▸ van 10)
  let _reciprocalInverse : Invertible (x⁻¹) := invertibleOfNonzero (inv_ne_zero nz)
  have z : aeval x p.reverse = 0 := by
    simpa only [invOf_eq_inv, inv_inv, ← aeval_def] using
      (eval₂_reverse_eq_zero_iff (algebraMap B E) x⁻¹ p).mpr y
  have rd : p.reverse ≠ 0 := reverse_eq_zero.not.mpr mon.ne_zero
  have monr : p.reverse.Monic := by
    have lc := leadingCoeff_ne_zero.mpr rd
    exact (by decide : ∀ a : B, a ≠ 0 → a = 1) _ lc
  exact
    (eq_of_monic_of_dvd_of_natDegree_le mon monr (minpoly.dvd B x z)
      p.reverse_natDegree_le)

private lemma factorCounts {E : Type*} [Field E] [Fintype E] [CharP E 2] [Algebra B E]
    (card : Fintype.card E = 2 ^ 20)
    (frob : ∀ z : E, ∀ n : ℕ, (minpoly B z).natDegree ∣ n ↔ z ^ (2 ^ n) = z) :
    let factors (d : ℕ) :=
      { p : B[X] // p.Monic ∧ Irreducible p ∧ p ∣ poly 1025 ∧ p.natDegree = d }
    Nat.card (factors 1) = 1 ∧
      Nat.card (factors 4) = 1 ∧
        Nat.card (factors 20) = 51 ∧
          (∀ p : B[X],
            p.Monic →
              Irreducible p →
                p ∣ poly 1025 →
                  p.reverse = p ∧
                    (p.natDegree = 1 ∨ p.natDegree = 4 ∨ p.natDegree = 20)) := by
  classical
  intro factors; let T := roots (E := E) 1025; let S := roots (E := E) 5
  let U (d : ℕ) := T.filter (fun x => (minpoly B x).natDegree = d); let p := poly 1025
  have sp := splitT card
  have nn : p ≠ 0 := by
    dsimp [p, poly]
    exact X_pow_sub_C_ne_zero (by decide : 0 < 1025) (1 : B)
  have sel (x : E) : x ∈ T ↔ x ^ 1025 = 1 := memRoots ..
  have sub : S ⊆ T := by
    intro x hx; apply (sel x).mpr
    rw [show 1025 = 5 * 205 by decide, pow_mul, (memRoots ..).mp hx, one_pow]
  have st : S.card = 5 := sizeRoots 5 (by decide) (card ▸ (by decide : 5 ∣ 2 ^ 20 - 1))
  have tt : T.card = 1025 :=
    sizeRoots 1025 (by decide) (card ▸ (by decide : 1025 ∣ 2 ^ 20 - 1))
  have os : (1 : E) ∈ S := (memRoots ..).mpr (one_pow 5)
  have md (x : E) (hx : x ∈ T) :
    (minpoly B x).natDegree = if x = 1 then 1 else if x ∈ S then 4 else 20 := by
    simpa only [memRoots, S] using degClass x ((sel x).mp hx) frob
  have u1 : U 1 = { 1 } := by
    ext x; simp only [U, Finset.mem_filter, Finset.mem_singleton]; constructor
    · rintro ⟨hx, h⟩; rw [md x hx] at h; split_ifs at h <;> simp_all
    · rintro rfl; exact ⟨sub os, by rw [md _ (sub os)]; simp⟩
  have u4 : U 4 = S.erase 1 := by
    ext x; simp only [U, Finset.mem_filter, Finset.mem_erase]; constructor
    · rintro ⟨hx, h⟩; rw [md x hx] at h; split_ifs at h <;> simp_all
    · rintro ⟨ne, mem⟩; exact ⟨sub mem, by rw [md _ (sub mem)]; simp [ne, mem]⟩
  have u20 : U 20 = T \ S := by
    ext x; simp only [U, Finset.mem_filter, Finset.mem_sdiff]; constructor
    · rintro ⟨hx, h⟩; rw [md x hx] at h; split_ifs at h <;> simp_all
    · rintro ⟨hx, hs⟩; have ne : x ≠ 1 := fun z => hs (z ▸ os)
      exact ⟨hx, by rw [md _ hx]; simp [ne, hs]⟩
  have splitFactor (g : B[X]) (dv : g ∣ p) : (g.map (algebraMap B E)).Splits :=
    sp.of_dvd (map_ne_zero nn) (map_dvd _ dv)
  have charact (g : B[X]) (mon : g.Monic) (ir : Irreducible g) (dv : g ∣ p) (x : E) :
    minpoly B x = g ↔ x ∈ g.rootSet E := by
    rw [mem_rootSet_of_ne ir.ne_zero]
    exact
      ⟨fun h => h ▸ minpoly.aeval B x, fun h =>
        (minpoly.eq_of_irreducible_of_monic ir h mon).symm⟩
  have incl (g : B[X]) (dv : g ∣ p) (x : E) (h : x ∈ g.rootSet E) : x ∈ T := by
    obtain ⟨t, ht⟩ := dv
    have z : aeval x p = 0 := by
      rw [ht, map_mul, aeval_eq_zero_of_mem_rootSet h, zero_mul]
    apply (sel _).mpr; simpa [p, poly, sub_eq_zero] using z
  have enum (g : B[X]) (mon : g.Monic) (ir : Irreducible g) (dv : g ∣ p) :
    ∃ x ∈ T, minpoly B x = g := by
    obtain ⟨x, hx⟩ :=
      (splitFactor g dv).exists_eval_eq_zero
        (by rw [degree_map]; exact ir.degree_pos.ne')
    have z : aeval x g = 0 := by simpa [aeval_def] using hx
    have rt := (mem_rootSet_of_ne ir.ne_zero).mpr z
    exact ⟨x, incl g dv x rt, (charact g mon ir dv x).mpr rt⟩
  have prop (x : E) (hx : x ∈ T) :
    (minpoly B x).Monic ∧ Irreducible (minpoly B x) ∧ minpoly B x ∣ p := by
    have i := Algebra.IsIntegral.isIntegral (R := B) x
    exact
      ⟨minpoly.monic i, minpoly.irreducible i,
        minpoly.dvd B x (by simp [p, poly, (sel _).mp hx])⟩
  have count (d : ℕ) : (U d).card = Nat.card (factors d) * d := by
    let image := (U d).image (minpoly B)
    have here (g : B[X]) :
      g ∈ image ↔ g.Monic ∧ Irreducible g ∧ g ∣ p ∧ g.natDegree = d := by
      constructor
      · rintro h; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨xt, dd⟩ := Finset.mem_filter.mp hx; have pp := prop x xt
        exact ⟨pp.1, pp.2.1, pp.2.2, dd⟩
      · rintro ⟨mo, ir, dv, dd⟩; obtain ⟨x, xt, h⟩ := enum g mo ir dv
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨xt, h ▸ dd⟩, h⟩
    have size : image.card = Nat.card (factors d) := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
        (Nat.card_congr (Equiv.subtypeEquivRight here))
    rw [← size]; apply imageCount; intro g hg; obtain ⟨mo, ir, dv, dd⟩ := (here g).mp hg
    have sets : (U d).filter (fun x => minpoly B x = g) = (g.rootSet E).toFinset := by
      ext x; simp only [Finset.mem_filter, U, Set.mem_toFinset, charact g mo ir dv x]
      exact
        ⟨fun h => h.2, fun h => ⟨⟨incl _ dv _ h, ((charact _ mo ir dv x).mpr h) ▸ dd⟩, h⟩⟩
    rw [sets, Set.toFinset_card]
    simpa using
      (card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible ir)
            (splitFactor g dv)).trans
        dd
  have h1 := count 1; have h4 := count 4; have h20 := count 20
  rw [u1, Finset.card_singleton] at h1; rw [u4, Finset.card_erase_of_mem os, st] at h4
  rw [u20, Finset.card_sdiff_of_subset sub, tt, st] at h20
  refine ⟨by omega, by omega, by omega, ?_⟩; intro g hm hi hd
  obtain ⟨x, xt, rfl⟩ := enum g hm hi hd; refine ⟨reciprocal x ((sel x).mp xt), ?_⟩
  rw [md x xt]; split_ifs <;> tauto

private abbrev coord {E : Type*} [Field E] (x : E) :=
  x + x⁻¹

private lemma coordEq {E : Type*} [Field E] {x y : E} (xn : x ≠ 0) (yn : y ≠ 0) :
    coord x = coord y ↔ x = y ∨ x = y⁻¹ := by
  constructor
  · intro h; dsimp [coord] at h; field_simp at h
    have p : (x - y) * (x * y - 1) = 0 := by linear_combination h
    exact
      (mul_eq_zero.mp p).imp sub_eq_zero.mp
        (fun e => by
          apply mul_right_cancel₀ yn
          rw [sub_eq_zero.mp e, inv_mul_cancel₀ yn])
  · rintro (rfl | rfl)
    · rfl
    · simp [coord, add_comm]

private lemma coordPow {E : Type*} [Field E] [CharP E 2] (x : E) (n : ℕ) :
    (coord x) ^ (2 ^ n) = coord (x ^ (2 ^ n)) := by
  rw [coord, add_pow_expChar_pow_of_commute 2 n (Commute.all _ _), inv_pow]

open Classical in
private lemma coordinateDegree {E : Type*} [Field E] [CharP E 2] [Algebra B E] (x : E)
    (hx : x ^ 1025 = 1) (one : x ≠ 1)
    (frob : ∀ z : E, ∀ n : ℕ, (minpoly B z).natDegree ∣ n ↔ z ^ (2 ^ n) = z) :
    (minpoly B (coord x)).natDegree = if x ^ 5 = 1 then 2 else 10 := by
  have xn : x ≠ 0 := by intro e; rw [e] at hx; norm_num at hx
  let u := Units.mk0 x xn
  have o : orderOf u ∣ 1025 := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext hx)
  have test (n : ℕ) :
    (minpoly B (coord x)).natDegree ∣ n ↔ orderOf u ∣ 2 ^ n - 1 ∨ orderOf u ∣ 2 ^ n + 1 := by
    rw [frob, coordPow, coordEq (pow_ne_zero _ xn) xn]; constructor
    · rintro (h | h)
      · left; apply orderOf_dvd_iff_pow_eq_one.mpr; apply Units.ext
        change x ^ (2 ^ n - 1) = 1; apply mul_right_cancel₀ xn
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow n 2 (by decide)), one_mul, h]
      · right; apply orderOf_dvd_iff_pow_eq_one.mpr; apply Units.ext
        change x ^ (2 ^ n + 1) = 1; rw [pow_succ, h, inv_mul_cancel₀ xn]
    · rintro (h | h)
      · left; have eq := congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp h)
        change x ^ (2 ^ n - 1) = 1 at eq
        rw [← Nat.sub_add_cancel (Nat.one_le_pow n 2 (by decide)), pow_succ, eq, one_mul]
      · right; apply mul_right_cancel₀ xn
        have eq := congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp h)
        change x ^ (2 ^ n + 1) = 1 at eq; rw [← pow_succ, eq, inv_mul_cancel₀ xn]
  have non : ¬orderOf u ∣ 1 := fun h =>
    one
      (by
        have eq := (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h))
        exact congrArg Units.val eq)
  by_cases five : x ^ 5 = 1
  · rw [ite_eq_left five]
    have d5 : orderOf u ∣ 5 := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext five)
    have d := (test 2).mpr (Or.inr d5)
    have neg : ¬(minpoly B (coord x)).natDegree ∣ 1 := by
      intro h; rcases (test 1).mp h with k | k
      · exact non k
      · exact non (Nat.dvd_gcd d5 k)
    have bound := Nat.le_of_dvd (by decide : 0 < 2) d
    interval_cases (minpoly B (coord x)).natDegree <;> norm_num at *
  · rw [ite_eq_right five]
    have nd : ¬orderOf u ∣ 5 := fun h =>
      five (congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp h))
    have d := (test 10).mpr (Or.inr o)
    have n5 : ¬(minpoly B (coord x)).natDegree ∣ 5 := by
      intro h
      rcases (test 5).mp h with k | k <;> exact nd ((Nat.dvd_gcd o k).trans (by decide))
    have n2 : ¬(minpoly B (coord x)).natDegree ∣ 2 := by
      intro h
      rcases (test 2).mp h with k | k <;> exact nd ((Nat.dvd_gcd o k).trans (by decide))
    have bound := Nat.le_of_dvd (by decide : 0 < 10) d
    interval_cases (minpoly B (coord x)).natDegree <;> norm_num at *

private abbrev tr {E : Type*} [Field E] (x : E) :=
  ∑ j : Fin 10, x ^ (2 ^ j.val)

private lemma traceBit {E : Type*} [Field E] [CharP E 2] (x : E) (h : x ^ 1024 = x) :
    tr x = 0 ∨ tr x = 1 := by
  have c : (2 : E) = 0 := CharP.cast_eq_zero _ _
  have e : (tr x) ^ 2 = tr x := by
    have m :
      ((frobenius E 2) (∑ j : Fin 10, x ^ (2 ^ j.val))) =
        ∑ j : Fin 10, (frobenius E 2) (x ^ (2 ^ j.val)) :=
      map_sum ..
    rw [show (tr x) ^ 2 = (frobenius E 2) (tr x) from rfl, m]
    simp [frobenius_def, Fin.sum_univ_succ, tr, ← pow_mul, h]; ring
  exact
    (mul_eq_zero.mp (show tr x * (tr x - 1) = 0 from by linear_combination e)).imp_right
      sub_eq_zero.mp

open Classical in
private lemma coordSet {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (complete : ∀ t : E, t ^ 1024 = t → ∃ x : E, x ^ 2 + t * x + 1 = 0)
    (AS : ∀ u : E, u ^ 1024 = u → ((∃ y : E, y ^ 1024 = y ∧ y ^ 2 + y = u) ↔ tr u = 0)) :
    let S := (roots (E := E) 1025).erase 1
    S.image coord = Finset.univ.filter (fun t : E => t ≠ 0 ∧ t ^ 1024 = t ∧ tr t⁻¹ = 1) := by
  classical
  intro S; have ch : (2 : E) = 0 := CharP.cast_eq_zero _ _
  have minus (x : E) : -x = x := by linear_combination -x * ch
  have fourth (w : E) : (w ^ 2) ^ 1024 = (w ^ 1024) ^ 2 := by ring
  have eqQ (t v : E) (hn : t ≠ 0) :
    v ^ 2 + t * v + 1 = 0 ↔ (v / t) ^ 2 + v / t = (t⁻¹) ^ 2 := by
    field_simp; constructor <;> intro e
    · linear_combination e - ch
    · linear_combination e + ch
  have tAS (t : E) (hn : t ≠ 0) (fix : t ^ 1024 = t) :
    (∃ y : E, y ^ 1024 = y ∧ y ^ 2 + t * y + 1 = 0) ↔ tr t⁻¹ = 0 := by
    rw [← AS _ (by rw [inv_pow, fix])]; constructor
    · rintro ⟨x, hx, q⟩; let u := x / t + t⁻¹; refine ⟨u, ?_, ?_⟩
      · dsimp [u]
        rw [show (1024 : ℕ) = 2 ^ 10 from rfl,
          add_pow_expChar_pow_of_commute 2 10 (Commute.all _ _), div_pow, inv_pow,
          show 2 ^ 10 = 1024 by decide, hx, fix]
      · have e := (eqQ t x hn).mp q; dsimp [u]
        linear_combination e + ((x / t) * t⁻¹ + (t⁻¹) ^ 2) * ch
    · rintro ⟨y, hy, eq⟩; refine ⟨t * (y + t⁻¹), ?_, (eqQ t _ hn).mpr ?_⟩
      · rw [mul_pow, show (1024 : ℕ) = 2 ^ 10 from rfl,
          add_pow_expChar_pow_of_commute 2 10 (Commute.all _ _), inv_pow,
          show 2 ^ 10 = 1024 by decide, hy, fix]
      · rw [mul_div_cancel_left₀ _ hn]; linear_combination eq + (y * t⁻¹ + t⁻¹) * ch
  have qa (x : E) (xn : x ≠ 0) : x ^ 2 + coord x * x + 1 = 0 := by
    dsimp [coord]
    field_simp; linear_combination (x ^ 2 + 1) * ch
  have coordOf (x t : E) (eq : x ^ 2 + t * x + 1 = 0) : coord x = t := by
    have nz : x ≠ 0 := by intro h; rw [h] at eq; simp at eq
    apply mul_right_cancel₀ nz; dsimp [coord]; rw [add_mul, inv_mul_cancel₀ nz]
    linear_combination eq - t * x * ch
  ext t; rw [Finset.mem_image, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩; have h := Finset.mem_erase.mp hx; have p := (memRoots ..).mp h.2
    have nz : x ≠ 0 := by intro eq; rw [eq] at p; norm_num at p
    have inv := (invCriterion nz).mpr p
    have diff : x ≠ x⁻¹ := by
      intro e; have s : x ^ 2 = 1 := by nth_rw 1 [sq, e]; rw [inv_mul_cancel₀ nz]
      have d1 : orderOf (Units.mk0 x nz) ∣ 1025 :=
        orderOf_dvd_iff_pow_eq_one.mpr (Units.ext p)
      have d2 : orderOf (Units.mk0 x nz) ∣ 2 :=
        orderOf_dvd_iff_pow_eq_one.mpr (Units.ext s)
      have d : orderOf (Units.mk0 x nz) ∣ 1 := (Nat.dvd_gcd d1 d2).trans (by decide)
      exact h.1 (congrArg Units.val (orderOf_eq_one_iff.mp (Nat.dvd_one.mp d)))
    have fn : (coord x) ^ 1024 = coord x := by
      rw [show (1024 : ℕ) = 2 ^ 10 from rfl, coordPow, show 2 ^ 10 = 1024 by
      decide, inv]
      simp [coord, add_comm]
    have t0 : coord x ≠ 0 := by
      intro zero; apply diff
      exact (eq_neg_of_add_eq_zero_left zero).trans (minus _)
    refine ⟨t0, fn, (traceBit _ (by rw [inv_pow, fn])).resolve_left ?_⟩; intro zero
    obtain ⟨y, fix, q⟩ := (tAS _ t0 fn).mpr zero
    have ny : y ≠ 0 := by intro e; rw [e] at q; simp at q
    have hy := (coordEq ny nz).mp (coordOf _ _ q); rcases hy with rfl | ee
    · exact diff (fix.symm.trans inv)
    · rw [ee, inv_pow, inv, inv_inv] at fix; exact diff fix
  · rintro ⟨hn, fix, tb⟩; obtain ⟨x, q⟩ := complete t fix
    have xn : x ≠ 0 := by intro e; rw [e] at q; simp at q
    have tc := coordOf _ _ q
    have no : x ^ 1024 ≠ x := fun fx =>
      one_ne_zero ((tb.symm.trans ((tAS _ hn fix).mp ⟨x, fx, q⟩)))
    have same : coord (x ^ 1024) = coord x := by
      change coord (x ^ (2 ^ 10)) = _
      rw [← coordPow, tc, show 2 ^ 10 = 1024 by decide, fix]
    have inv := ((coordEq (pow_ne_zero _ xn) xn).mp same).resolve_left no
    refine
      ⟨x,
        Finset.mem_erase.mpr
          ⟨fun e => no (by rw [e, one_pow]),
            (memRoots ..).mpr ((invCriterion xn).mp inv)⟩,
        tc⟩

open Classical in
private lemma coordinateCounts {E : Type*} [Field E] [CharP E 2] [Fintype E] [Algebra B E]
    (card : Fintype.card E = 2 ^ 20)
    (frob : ∀ z : E, ∀ n : ℕ, (minpoly B z).natDegree ∣ n ↔ z ^ (2 ^ n) = z)
    (complete : ∀ t : E, t ^ 1024 = t → ∃ x : E, x ^ 2 + t * x + 1 = 0)
    (AS : ∀ u : E, u ^ 1024 = u → ((∃ y : E, y ^ 1024 = y ∧ y ^ 2 + y = u) ↔ tr u = 0)) :
    let S := (roots (E := E) 1025).erase 1
    let V := Finset.univ.filter (fun t : E => t ≠ 0 ∧ t ^ 1024 = t ∧ tr t⁻¹ = 1)
    S.image coord = V ∧
      (∀ t ∈ V, (S.filter (fun x => coord x = t)).card = 2) ∧
        V.card = 512 ∧
          (V.filter (fun t => (minpoly B t).natDegree = 2)).card = 2 ∧
            (V.filter (fun t => (minpoly B t).natDegree = 10)).card = 510 := by
  classical
  intro S V; let U := (roots (E := E) 5).erase 1
  have eq : S.image coord = V := coordSet complete AS
  have fiber (d : ℕ) (odd : Odd d) (pos : 0 < d) (z : E)
    (hz : z ∈ ((roots d).erase 1).image coord) :
    (((roots d).erase 1).filter (fun x => coord x = z)).card = 2 := by
    obtain ⟨x, mem, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ne, rt⟩ := Finset.mem_erase.mp mem; have xd := (memRoots ..).mp rt
    have xn : x ≠ 0 := by intro h; rw [h, zero_pow pos.ne'] at xd; exact zero_ne_one xd
    have inv : (x⁻¹) ^ d = 1 := by rw [inv_pow, xd, inv_one]
    have ineq : x⁻¹ ≠ 1 := by simpa using ne
    have sep : x ≠ x⁻¹ := by
      intro h; have sq : x ^ 2 = 1 := by nth_rw 1 [sq, h]; rw [inv_mul_cancel₀ xn]
      obtain ⟨k, hk⟩ := odd
      rw [hk, pow_add, pow_mul, sq, one_pow, pow_one, one_mul] at xd; exact ne xd
    have set : ((roots d).erase 1).filter (fun y => coord y = coord x) = {x, x⁻¹} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase, memRoots, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hy⟩, he⟩
        exact
          (coordEq (by rintro rfl; rw [zero_pow pos.ne'] at hy; exact zero_ne_one hy)
                xn).mp
            he
      · rintro (rfl | rfl)
        · exact ⟨⟨ne, xd⟩, rfl⟩
        · exact ⟨⟨ineq, inv⟩, by simp [coord, add_comm]⟩
    rw [set, Finset.card_pair sep]
  have sc : S.card = 1024 := by
    rw [Finset.card_erase_of_mem ((memRoots ..).mpr (one_pow 1025)),
      sizeRoots 1025 (by decide) (card ▸ (by decide : 1025 ∣ 2 ^ 20 - 1))]
  have uc : U.card = 4 := by
    rw [Finset.card_erase_of_mem ((memRoots ..).mpr (one_pow 5)),
      sizeRoots 5 (by decide) (card ▸ (by decide : 5 ∣ 2 ^ 20 - 1))]
  have two := fiber 1025 (by decide) (by decide); have hc := imageCount S coord 2 two
  rw [eq, sc] at hc; have vc : V.card = 512 := by omega
  have ud := imageCount U coord 2 (fiber 5 (by decide) (by decide)); rw [uc] at ud
  have sub : U ⊆ S := by
    intro x hx; obtain ⟨ne, r⟩ := Finset.mem_erase.mp hx
    exact
      Finset.mem_erase.mpr
        ⟨ne,
          (memRoots ..).mpr
            (by rw [show 1025 = 5 * 205 by decide, pow_mul, (memRoots ..).mp r, one_pow])⟩
  have deg {x : E} (hx : x ∈ S) :
    (minpoly B (coord x)).natDegree = if x ^ 5 = 1 then 2 else 10 :=
    coordinateDegree x ((memRoots ..).mp (Finset.mem_erase.mp hx).2)
      (Finset.mem_erase.mp hx).1 frob
  have small : V.filter (fun t => (minpoly B t).natDegree = 2) = U.image coord := by
    ext t; rw [Finset.mem_filter, ← eq]; constructor
    · rintro ⟨imageMem, hd⟩; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp imageMem
      rw [deg hx] at hd; split_ifs at hd with h
      · exact Finset.mem_image.mpr
          ⟨x, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, (memRoots ..).mpr h⟩,
            rfl⟩
      · contradiction
    · intro imageMem; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp imageMem
      exact
        ⟨Finset.mem_image_of_mem _ (sub hx), by
          rw [deg (sub hx), ite_eq_left ((memRoots ..).mp (Finset.mem_erase.mp hx).2)]⟩
  have large :
    V.filter (fun t => (minpoly B t).natDegree = 10) =
      V \ V.filter (fun t => (minpoly B t).natDegree = 2) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_sdiff]; by_cases h : t ∈ V
    · simp only [h, true_and]; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (eq.symm ▸ h)
      rw [deg hx]; split_ifs <;> decide
    · simp [h]
  have i : (V.filter (fun t => (minpoly B t).natDegree = 2)).card = 2 := by
    rw [small]
    omega
  refine ⟨eq, eq ▸ two, vc, i, ?_⟩
  rw [large, Finset.card_sdiff_of_subset (Finset.filter_subset ..), i, vc]

open Classical in
/-- **Self-reciprocal binary factors on a norm-one group.** In the quadratic extension
of the field of 1024 elements, the 1024th-power Frobenius sends exactly 1025 nonzero
elements to their inverses. Over the two-element field, $X^{1025}-1$ has one linear
factor, one irreducible quartic and 51 irreducible factors of degree twenty. All its
monic irreducible factors equal their reciprocal polynomials.

On removing the identity, $x\mapsto x+x^{-1}$ is two-to-one onto the 512 nonzero
base-field elements $t$ for which the absolute trace of $1/t$ equals one. Exactly
two of these parameters have degree two over the prime field; the other 510 have
degree ten. The base field is described by $t^{1024}=t$. Use the usual finite-field
inputs: the degree of an element over the prime field divides $n$ exactly when the
$2^n$-power map fixes it; every quadratic $X^2+tX+1$ over the base field splits in
the quadratic extension; and the image of $y\mapsto y^2+y$ on the base field is the
kernel of its absolute trace. The fiber sizes and the reciprocal factorization are
consequences, not inputs.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf),
version 5.10, Exercises A-24 and A-51, pp. 124 and 127, and the norm-kernel argument
on p. 138. The factorization and trace-coordinate counts are deductions. -/
public theorem norm_one_torus_self_reciprocal_degree_twenty (E : Type) [Field E]
    [Fintype E] [CharP E 2] [Algebra (ZMod 2) E] (card : Fintype.card E = 2 ^ 20)
    (frob : ∀ z : E, ∀ n : ℕ, (minpoly (ZMod 2) z).natDegree ∣ n ↔ z ^ (2 ^ n) = z)
    (quadratic : ∀ t : E, t ^ 1024 = t → ∃ x : E, x ^ 2 + t * x + 1 = 0)
    (traceTest :
      ∀ u : E,
        u ^ 1024 = u →
          ((∃ y : E, y ^ 1024 = y ∧ y ^ 2 + y = u) ↔
            (∑ j : Fin 10, u ^ (2 ^ j.val)) = 0)) :
    let f := (X ^ 1025 - 1 : (ZMod 2)[X])
    let factors (d : ℕ) :=
      { g : (ZMod 2)[X] // g.Monic ∧ Irreducible g ∧ g ∣ f ∧ g.natDegree = d }
    let T := Finset.univ.filter (fun x : E => x ^ 1025 = 1)
    let S := T.erase 1
    let V :=
      Finset.univ.filter
        (fun t : E => t ≠ 0 ∧ t ^ 1024 = t ∧ (∑ j : Fin 10, (t⁻¹) ^ (2 ^ j.val)) = 1)
    Nat.card { x : E // x ≠ 0 ∧ x ^ 1024 = x⁻¹ } = 1025 ∧
      Nat.card (factors 1) = 1 ∧
        Nat.card (factors 4) = 1 ∧
          Nat.card (factors 20) = 51 ∧
            (∀ g : (ZMod 2)[X],
                g.Monic →
                  Irreducible g →
                    g ∣ f →
                      g.reverse = g ∧
                        (g.natDegree = 1 ∨ g.natDegree = 4 ∨ g.natDegree = 20)) ∧
              S.image (fun x => x + x⁻¹) = V ∧
                (∀ t ∈ V, (S.filter (fun x => x + x⁻¹ = t)).card = 2) ∧
                  V.card = 512 ∧
                    (V.filter (fun t => (minpoly (ZMod 2) t).natDegree = 2)).card = 2 ∧
                      (V.filter (fun t => (minpoly (ZMod 2) t).natDegree = 10)).card =
                        510 := by
  intro f factors T S V; obtain ⟨one, four, twenty, recip⟩ := factorCounts card frob
  refine ⟨?_, one, four, twenty, recip, coordinateCounts card frob quadratic traceTest⟩
  have test (x : E) : x ≠ 0 ∧ x ^ 1024 = x⁻¹ ↔ x ∈ roots 1025 := by
    rw [memRoots]; constructor
    · rintro ⟨nz, h⟩; exact (invCriterion nz).mp h
    · intro h; have nz : x ≠ 0 := by rintro rfl; norm_num at h
      exact ⟨nz, (invCriterion nz).mpr h⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    (Nat.card_congr (Equiv.subtypeEquivRight test)).trans
      (show Nat.card ↥(roots (E := E) 1025) = 1025 by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe,
          sizeRoots 1025 (by decide) (card ▸ (by decide : 1025 ∣ 2 ^ 20 - 1))])


end FiniteField
