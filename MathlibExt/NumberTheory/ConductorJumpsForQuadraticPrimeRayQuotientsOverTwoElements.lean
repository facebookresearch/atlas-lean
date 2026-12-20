/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Combinatorics.Colex
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Conductor jumps in a quadratic-prime ray tower
-/
namespace WildQuadraticRayQuotients
open Finset Polynomial
private abbrev K :=
  ZMod 2

private abbrev Pol :=
  Polynomial K

private noncomputable def poly (n : ℕ) : Pol :=
  ∑ j ∈ n.bitIndices.toFinset, X ^ j

private def bit (n j : ℕ) : K :=
  if n.testBit j then 1 else 0

private lemma cf (n j : ℕ) : (poly n).coeff j = bit n j := by
  unfold poly bit
  rw [finsetSum_coeff]; simp only [coeff_X_pow]; simp [Finset.sum_ite_eq]

private lemma xorPoly (u v : ℕ) : poly (u ^^^ v) = poly u + poly v := by
  ext j
  rw [coeff_add, cf, cf, cf]; unfold bit; rw [Nat.testBit_xor]
  cases u.testBit j <;> cases v.testBit j <;> decide

private lemma shiftPoly (u j : ℕ) : poly (u <<< j) = poly u * X ^ j := by
  ext k
  rw [cf, coeff_mul_X_pow', cf]; unfold bit; rw [Nat.testBit_shiftLeft]
  by_cases h : j ≤ k <;> simp [h]

private lemma powPoly (j : ℕ) : poly (2 ^ j) = X ^ j := by
  ext k; rw [cf, coeff_X_pow]
  simp [bit, Nat.testBit_two_pow, eq_comm]

private lemma zeroPoly : poly 0 = 0 := by simp [poly]

private lemma rangePack (x : Pol) (n : ℕ) (h : x.natDegree < n) :
    ∃ j : Fin (2 ^ n), poly j.val = x := by
  let m : ℕ := ∑ i ∈ x.support, 2 ^ i
  have bound : m < 2 ^ n := by
    have inc : x.support ⊆ range n := fun i hi =>
      mem_range.mpr (lt_of_le_of_lt (le_natDegree_of_mem_supp i hi) h)
    have t :=
      Finset.sum_le_sum_of_subset_of_nonneg inc (f := fun i => 2 ^ i)
        (fun _ _ _ => Nat.zero_le _)
    have all (t : ℕ) : (∑ j ∈ range t, 2 ^ j) + 1 = 2 ^ t := by
      induction t with
      | zero => simp
      | succ k ih => rw [sum_range_succ, pow_succ]; omega
    have eq := all n
    unfold m; omega
  refine ⟨⟨m, bound⟩, ?_⟩; change poly m = x; ext j; rw [cf]
  have eq : m.testBit j = true ↔ j ∈ x.support := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
    change j ∈ (∑ i ∈ x.support, 2 ^ i).bitIndices.toFinset ↔ _
    rw [Finset.toFinset_bitIndices_sum_two_pow]
  unfold bit; by_cases e : j ∈ x.support
  · rw [ite_eq_left (eq.2 e)]
    exact ((by decide +kernel : ∀ z : K, z ≠ 0 → z = 1) _ (mem_support_iff.mp e)).symm
  · rw [ite_eq_right (fun h => e (eq.1 h))]; exact (notMem_support_iff.mp e).symm

private def pm (a b : ℕ) : ℕ :=
  b.bitIndices.foldr (fun j z => (a <<< j) ^^^ z) 0

private lemma timesPoly (a b : ℕ) : poly (pm a b) = poly a * poly b := by
  have eq (l : List ℕ) :
    poly (l.foldr (fun j z => (a <<< j) ^^^ z) 0) =
      poly a * (l.map (fun j => (X : Pol) ^ j)).sum := by
    induction l with
    | nil => simp [zeroPoly]
    | cons j l ih =>
      simp only [List.foldr_cons, xorPoly, shiftPoly, ih, List.map_cons, List.sum_cons,
        mul_add]
  rw [pm, eq]; unfold poly; congr 1
  exact (List.sum_toFinset (fun j => (X : Pol) ^ j) Nat.bitIndices_nodup).symm

private lemma polyInj : Function.Injective poly := by
  intro a b h
  apply Nat.eq_of_testBit_eq; intro j; have e := congrArg (fun f : Pol => f.coeff j) h
  change (poly a).coeff j = (poly b).coeff j at e; rw [cf, cf] at e; unfold bit at e
  cases ha : a.testBit j <;> cases hb : b.testBit j <;> simp_all

private lemma bounded {x : ℕ} {n : ℕ} (hn : 0 < n) : (poly x).natDegree < n ↔ x < 2 ^ n := by
  constructor
  · intro h; obtain ⟨w, e⟩ := rangePack _ n h; exact polyInj e ▸ w.isLt
  · intro h; apply lt_of_le_of_lt (b := n - 1) _ (by omega)
    apply natDegree_le_iff_coeff_eq_zero.mpr; intro j hj; rw [cf]
    have lt : x < 2 ^ j := lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    have e : x.testBit j = false := Nat.testBit_lt_two_pow lt; rw [bit, e]; rfl

private noncomputable def primeP : Pol :=
  X ^ 2 + X + 1

private lemma mon : primeP.Monic := by unfold primeP; monicity!

private lemma degP : primeP.natDegree = 2 := by unfold primeP; compute_degree!

private lemma irr : Irreducible primeP := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [degP]; decide
  · intro x; change ¬eval x primeP = 0
    simpa [primeP] using (by decide +kernel : ∀ x : K, x ^ 2 + x + 1 ≠ 0) x

private lemma p7 : poly 7 = primeP := by
  change poly (2 ^ 2 ^^^ 2 ^ 1 ^^^ 2 ^ 0) = _
  rw [xorPoly, xorPoly, powPoly, powPoly, powPoly]; simp [primeP]

private lemma p1 : poly 1 = 1 := by simpa using powPoly 0

private abbrev I :=
  Fin 7

private abbrev J :=
  Fin 6

private def r (i : I) : ℕ :=
  i.val + 1

private def pw (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => pm (pw x n) x

private lemma pwVal (x n : ℕ) : poly (pw x n) = poly x ^ n := by
  induction n with
  | zero => simp [pw, p1]
  | succ n ih => rw [pw, timesPoly, ih, pow_succ]

private def modulus (i : I) : ℕ :=
  pw 7 (r i)

private abbrev R (i : I) :=
  AdjoinRoot (primeP ^ r i)

private noncomputable def readW (i : I) (a : ℕ) : R i :=
  AdjoinRoot.mk _ (poly a)

private lemma modZero (i : I) : readW i (modulus i) = 0 := by
  rw [readW, modulus, pwVal, p7, AdjoinRoot.mk_self]

private def remn (m b : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x => remn m b j (if x.testBit (b + j) then x ^^^ (m <<< j) else x)

private lemma remVal (i : I) (n x : ℕ) :
    readW i (remn (modulus i) (2 * r i) n x) = readW i x := by
  induction n generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [remn, ih]; split
    · unfold readW
      rw [xorPoly, shiftPoly, map_add, map_mul,
        show AdjoinRoot.mk _ (poly (modulus i)) = 0 from modZero i, zero_mul, add_zero]
    · rfl

private def times (i : I) (a b : ℕ) : ℕ :=
  remn (modulus i) (2 * r i) 16 (pm a b)

private lemma timesVal (i : I) (a b : ℕ) :
    readW i (times i a b) = readW i a * readW i b := by
  rw [times, remVal]; unfold readW
  rw [timesPoly, map_mul]

private def powW (i : I) (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => times i (powW i a n) a

private lemma readOne (i : I) : readW i 1 = 1 := by rw [readW, p1, map_one]

private lemma powVal (i : I) (a n : ℕ) : readW i (powW i a n) = (readW i a) ^ n := by
  induction n with
  | zero => simp [powW, readOne]
  | succ k ih => rw [powW, timesVal, ih, pow_succ]

private def gen (j : J) : ℕ :=
  (![2, 6, 1 ^^^ pw 7 3, 1 ^^^ (pw 7 3 <<< 1), 1 ^^^ pw 7 5, 1 ^^^ (pw 7 5 <<< 1)] :
      J → ℕ)
    j

private def ord (i : I) (j : J) : ℕ :=
  (![![3, 1, 1, 1, 1, 1], ![6, 2, 1, 1, 1, 1], ![12, 4, 1, 1, 1, 1], ![12, 4, 2, 2, 1, 1],
        ![24, 8, 2, 2, 1, 1], ![24, 8, 2, 2, 2, 2], ![24, 8, 4, 4, 2, 2]]
      i)
    j

private instance instOrd (i : I) (j : J) : NeZero (ord i j) :=
  ⟨(by decide +kernel : ∀ i : I, ∀ j : J, ord i j ≠ 0) i j⟩

private abbrev Group (i : I) :=
  ∀ j : J, ZMod (ord i j)

private def product (i : I) (f : J → ℕ) : ℕ :=
  (List.finRange 6).foldr (fun j u => times i (powW i (gen j) (f j)) u) 1

private lemma productVal (i : I) (f : J → ℕ) :
    readW i (product i f) = ∏ j : J, (readW i (gen j)) ^ (f j) := by
  have e (l : List J) :
    readW i (l.foldr (fun j u => times i (powW i (gen j) (f j)) u) 1) =
      (l.map (fun j => (readW i (gen j)) ^ (f j))).prod := by
    induction l with
    | nil => exact readOne i
    | cons j l ih =>
      simp only [List.foldr_cons, timesVal, powVal, ih, List.map_cons, List.prod_cons]
  exact (e _).trans ((List.prod_toFinset _ (List.nodup_finRange 6)).symm.trans (by simp))

private lemma smallInj (i : I) {x y : ℕ} (hx : x < 2 ^ (2 * r i)) (hy : y < 2 ^ (2 * r i))
    (h : readW i x = readW i y) : x = y := by
  have d := AdjoinRoot.mk_eq_mk.mp h; apply polyInj; apply sub_eq_zero.mp; by_contra ne
  have deg : (primeP ^ r i).natDegree ≤ (poly x - poly y).natDegree :=
    natDegree_le_of_dvd d ne
  rw [natDegree_pow, degP] at deg; have u := natDegree_sub_le (poly x) (poly y)
  have pos : 0 < 2 * r i := by unfold r; omega
  have a := (bounded pos).2 hx; have b := (bounded pos).2 hy; omega

private lemma period : ∀ i : I, ∀ j : J, powW i (gen j) (ord i j) = 1 := by decide +kernel

private def digits (i : I) (b j : J) (m : Fin 64) : ℕ :=
  if m.val.testBit j.val then ord i j / (b.val + 2) else 0

private def select (i : I) (k : Fin 3) (j : J) : ℕ :=
  if j = 0 then ord i j / 3 * k.val else 0

private lemma cantTwo :
    ∀ i : I,
      ∀ m : Fin 64,
        let f := fun j => digits i 0 j m
        let p := product i f
        p < 2 ^ (2 * r i) ∧ (p = 1 → ∀ j : J, (f j : ZMod (ord i j)) = 0) :=
  by decide +kernel

private lemma cantThree :
    ∀ i : I,
      ∀ k : Fin 3,
        let f := select i k
        let p := product i f
        p < 2 ^ (2 * r i) ∧ (p = 1 → ∀ j : J, (f j : ZMod (ord i j)) = 0) :=
  by decide +kernel

private lemma twoChoices :
    ∀ i : I, ∀ j : J, ∀ x : ZMod (ord i j), 2 • x = 0 → x.val = 0 ∨ x.val = ord i j / 2 :=
  by decide +kernel

private lemma threeChoices :
    ∀ i : I,
      ∀ j : J,
        ∀ x : ZMod (ord i j),
          3 • x = 0 →
            if j = 0 then ∃ k : Fin 3, x.val = ord i j / 3 * k.val else x.val = 0 :=
  by decide +kernel

private noncomputable def ev (i : I) (v : Group i) : R i :=
  ∏ j : J, (readW i (gen j)) ^ (v j).val

private lemma evAdd (i : I) (x y : Group i) : ev i (x + y) = ev i x * ev i y := by
  unfold ev; rw [← prod_mul_distrib]; apply prod_congr rfl; intro j _
  change (readW i (gen j)) ^ ((x j + y j).val) = _; rw [ZMod.val_add, ← pow_add]
  let v := (x j).val + (y j).val
  have p : (readW i (gen j)) ^ (ord i j) = 1 := by rw [← powVal, period, readOne]
  calc
    (readW i (gen j)) ^ (v % ord i j) =
        (readW i (gen j)) ^ (v % ord i j) *
          (readW i (gen j) ^ (ord i j)) ^ (v / ord i j) :=
      by rw [p, one_pow, mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

private lemma evZero (i : I) : ev i 0 = 1 := by unfold ev; simp

private lemma evSMul (i : I) (v : Group i) (m : ℕ) : ev i (m • v) = ev i v ^ m := by
  induction m with
  | zero => simp [evZero]
  | succ n ih => rw [succ_nsmul, evAdd, ih, pow_succ]

private lemma two (i : I) (x : Group i) (z : 2 • x = 0) (h : ev i x = 1) : x = 0 := by
  have choices (j : J) := twoChoices i j (x j) (congrFun z j)
  let mask : ℕ :=
    ∑ j ∈ ((univ : Finset J).filter (fun j => (x j).val ≠ 0)).image Fin.val, 2 ^ j
  have value (j : J) : mask.testBit j.val = true ↔ (x j).val ≠ 0 := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset]; unfold mask
    rw [Finset.toFinset_bitIndices_sum_two_pow]; simp [Fin.ext_iff.symm]
  have bound : mask < 64 := by
    have sub :
      ((univ : Finset J).filter (fun j => (x j).val ≠ 0)).image Fin.val ⊆ range 6 := by
      intro k hk; obtain ⟨j, _, rfl⟩ := mem_image.mp hk; exact mem_range.mpr j.isLt
    have hh :=
      sum_le_sum_of_subset_of_nonneg sub (f := fun k => 2 ^ k)
        (fun _ _ _ => Nat.zero_le _)
    exact lt_of_le_of_lt hh (by decide)
  let m : Fin 64 := ⟨mask, bound⟩
  have dig (j : J) : digits i 0 j m = (x j).val := by
    unfold digits; change (if mask.testBit j.val then ord i j / 2 else 0) = _
    by_cases e : (x j).val = 0
    · simp [e, value]
    · rw [ite_eq_left ((value j).2 e)]; exact ((choices j).resolve_left e).symm
  have hh : product i (fun j => digits i 0 j m) = 1 :=
    smallInj i (cantTwo i m).1
      (by have v := i.isLt; unfold r; exact Nat.one_lt_two_pow (by omega))
      (by rw [productVal, readOne]; simpa only [dig, ev] using h)
  funext j; change x j = 0
  simpa only [dig, ZMod.natCast_zmod_val] using (cantTwo i m).2 hh j

private lemma three (i : I) (x : Group i) (z : 3 • x = 0) (h : ev i x = 1) : x = 0 := by
  have choices (j : J) := threeChoices i j (x j) (congrFun z j)
  obtain ⟨k, hk⟩ := choices 0
  have dig (j : J) : select i k j = (x j).val := by
    unfold select; by_cases e : j = 0
    · subst j; simpa using hk.symm
    · rw [ite_eq_right e]; symm; simpa only [e, ↓reduceIte] using choices j
  have hh : product i (select i k) = 1 :=
    smallInj i (cantThree i k).1 (by unfold r; exact Nat.one_lt_two_pow (by omega))
      (by rw [productVal, readOne]; simpa only [dig, ev] using h)
  funext j; change x j = 0
  simpa only [dig, ZMod.natCast_zmod_val] using (cantThree i k).2 hh j

private lemma evKer (i : I) (x : Group i) (h : ev i x = 1) : x = 0 := by
  have z : 24 • x = 0 :=
    funext
      (fun j =>
        (by decide +kernel : ∀ i : I, ∀ j : J, ∀ v : ZMod (ord i j), 24 • v = 0) i j _)
  have kill (n : ℕ) : ev i (n • x) = 1 := by rw [evSMul, h, one_pow]
  have z12 : 12 • x = 0 :=
    two i _ (by norm_num only [smul_smul, Nat.reduceMul]; exact z) (kill 12)
  have z6 : 6 • x = 0 :=
    two i _ (by norm_num only [smul_smul, Nat.reduceMul]; exact z12) (kill 6)
  have z3 : 3 • x = 0 :=
    two i _ (by norm_num only [smul_smul, Nat.reduceMul]; exact z6) (kill 3)
  exact three i x z3 h

private lemma inj (i : I) : Function.Injective (ev i) := by
  intro x y eq
  have k : ev i (x - y) = 1 := by
    rw [sub_eq_add_neg, evAdd, eq, ← evAdd, add_neg_cancel, evZero]
  exact sub_eq_zero.mp (evKer i _ k)

private lemma cardR (n : ℕ) : Nat.card (AdjoinRoot (primeP ^ n)) = 4 ^ n := by
  let B := (AdjoinRoot.powerBasis' (mon.pow n)).basis
  have e := Nat.card_congr B.equivFun.toEquiv
  change
    Nat.card (AdjoinRoot (primeP ^ n)) = Nat.card (Fin ((primeP ^ n).natDegree) → K) at e
  rw [e, Nat.card_fun, Nat.card_fin, Nat.card_zmod, natDegree_pow, degP, Nat.mul_comm,
    pow_mul]
  rfl

private noncomputable def pre (n : ℕ) (x : AdjoinRoot (primeP ^ n)) : Pol :=
  Classical.choose (AdjoinRoot.mk_surjective x)

private lemma repPre (n : ℕ) (x : AdjoinRoot (primeP ^ n)) :
    AdjoinRoot.mk _ (pre n x) = x :=
  Classical.choose_spec (AdjoinRoot.mk_surjective x)

private noncomputable def non (i : I) (v : AdjoinRoot (primeP ^ i.val)) : R i :=
  AdjoinRoot.mk _ (primeP * pre i.val v)

private lemma nonInj (i : I) : Function.Injective (non i) := by
  intro x y h
  have d := AdjoinRoot.mk_eq_mk.mp h
  rw [← mul_sub, show primeP ^ r i = primeP * primeP ^ i.val by
  exact pow_succ' ..] at d
  rw [← repPre i.val x, ← repPre i.val y]; apply AdjoinRoot.mk_eq_mk.mpr
  exact (mul_dvd_mul_iff_left mon.ne_zero).mp d

private lemma nonIs (i : I) (v : AdjoinRoot (primeP ^ i.val)) : ¬IsUnit (non i v) := by
  let h : primeP ∣ primeP ^ r i := dvd_pow_self _ (by unfold r; omega)
  let _ : Fact (Irreducible primeP) := ⟨irr⟩
  let f :=
    AdjoinRoot.lift (AdjoinRoot.of primeP) (AdjoinRoot.root primeP) (f := primeP ^ r i)
      (by
        rw [← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq,
          AdjoinRoot.mk_eq_zero]
        exact h)
  intro u
  have e : f (non i v) = 0 := by
    unfold non f
    rw [AdjoinRoot.lift_mk, ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq,
      map_mul, AdjoinRoot.mk_self, zero_mul]
  exact (u.map f).ne_zero e

private noncomputable def unit (i : I) (x : Group i) : (R i)ˣ :=
  ⟨ev i x, ev i (-x), by rw [← evAdd, add_neg_cancel, evZero], by
    rw [← evAdd, neg_add_cancel, evZero]⟩

private lemma full (i : I) : Function.Surjective (unit i) := by
  let F : Group i ⊕ AdjoinRoot (primeP ^ i.val) → R i := Sum.elim (ev i) (non i)
  have injF : Function.Injective F := by
    intro x y e
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (inj i e)
      | inr y =>
        exact
          False.elim
            (nonIs i y
              (by change ev i x = non i y at e; rw [← e]; exact (unit i x).isUnit))
    | inr x =>
      cases y with
      | inl y =>
        exact
          False.elim
            (nonIs i x (by change non i x = ev i y at e; rw [e]; exact (unit i y).isUnit))
      | inr y => exact congrArg Sum.inr (nonInj i e)
  have cardG : Nat.card (Group i) = ∏ j : J, ord i j := by rw [Nat.card_pi]; simp
  have fprev : Finite (AdjoinRoot (primeP ^ i.val)) :=
    Finite.of_equiv _
      ((AdjoinRoot.powerBasis' (mon.pow i.val)).basis.equivFun.toEquiv).symm
  have ft : Finite (R i) :=
    Finite.of_equiv _
      ((AdjoinRoot.powerBasis' (mon.pow (r i))).basis.equivFun.toEquiv).symm
  have eq : Nat.card (Group i ⊕ AdjoinRoot (primeP ^ i.val)) = Nat.card (R i) := by
    rw [Nat.card_sum, cardG, cardR, cardR]
    exact (by decide +kernel : ∀ i : I, (∏ j : J, ord i j) + 4 ^ i.val = 4 ^ (r i)) i
  have onto := ((Nat.bijective_iff_injective_and_card F).2 ⟨injF, eq⟩).2; intro u
  obtain ⟨v, e⟩ := onto u.val; rcases v with v | v
  · exact ⟨v, Units.ext e⟩
  · exact False.elim (nonIs i v (by change non i v = u.val at e; rw [e]; exact u.isUnit))

private noncomputable def iso (i : I) : Group i ≃+ Additive (R i)ˣ :=
  AddEquiv.ofBijective
    ({ toFun := fun x => Additive.ofMul (unit i x),
        map_zero' := by apply Units.ext; exact evZero i,
        map_add' := fun x y => by apply Units.ext; exact evAdd i x y } :
      Group i →+ Additive (R i)ˣ)
    ⟨fun _ _ e => inj i (congrArg (fun u : Additive (R i)ˣ => u.toMul.val) e), full i⟩

private def keep (j : Fin 4) : J :=
  ⟨j.val + 2, by omega⟩

private abbrev Ray (i : I) :=
  ∀ j : Fin 4, ZMod (ord i (keep j))

private def drop (i : I) : Group i →+ Ray i
    where
  toFun x j := x (keep j)
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma dropOnto (i : I) : Function.Surjective (drop i) := by
  intro y
  let x : Group i := Fin.cons 0 (Fin.cons 0 y); refine ⟨x, ?_⟩; funext j
  fin_cases j <;> rfl

private noncomputable def quotient (i : I) : Additive (R i)ˣ →+ Ray i :=
  (drop i).comp (iso i).symm.toAddMonoidHom

private lemma head0 (i : I) : readW i (gen 0) = AdjoinRoot.root _ := by
  change AdjoinRoot.mk _ (poly 2) = _
  rw [show poly 2 = X by simpa using powPoly 1, AdjoinRoot.mk_X]

private lemma head1 (i : I) :
    readW i (gen 1) = AdjoinRoot.root _ * (AdjoinRoot.root _ + 1) := by
  change AdjoinRoot.mk _ (poly 6) = _
  rw [show poly 6 = X ^ 2 + X by
      change poly (2 ^ 2 ^^^ 2 ^ 1) = _
      rw [xorPoly, powPoly, powPoly, pow_one],
    map_add, map_pow, AdjoinRoot.mk_X]
  ring

private lemma tailZero (i : I) (x : Group i) (h : drop i x = 0) :
    ∀ j : J, 2 ≤ j.val → x j = 0 := by
  intro j h2
  let k : Fin 4 := ⟨j.val - 2, by have v := j.isLt; omega⟩
  have eq : keep k = j := by apply Fin.ext; change j.val - 2 + 2 = j.val; omega
  have hh := congrFun h k; change x (keep k) = 0 at hh; rw [eq] at hh; exact hh

private lemma kerEq (i : I) (u : (R i)ˣ) :
    quotient i (Additive.ofMul u) = 0 ↔
      ∃ a b : ℕ, u.val = (AdjoinRoot.root _ : R i) ^ a * (AdjoinRoot.root _ + 1) ^ b := by
  let t := AdjoinRoot.root (primeP ^ r i)
  let x : Group i := (iso i).symm (Additive.ofMul u)
  have e : ev i x = u.val :=
    congrArg (fun v : Additive (R i)ˣ => v.toMul.val) ((iso i).apply_symm_apply _)
  have valEq (y : Group i) (tail : drop i y = 0) :
    ev i y = t ^ (y 0).val * (t * (t + 1)) ^ (y 1).val := by
    have z := tailZero i y tail
    unfold ev
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, show (0 : Fin 5).succ = 1 by rfl, head0,
      head1]
    have ee : (∏ j : Fin 4, (readW i (gen j.succ.succ)) ^ (y j.succ.succ).val) = 1 :=
      prod_eq_one (fun j _ => by rw [z _ (by simp), ZMod.val_zero, pow_zero])
    rw [ee, mul_one]
  constructor
  · intro h; change drop i x = 0 at h; let b : ℕ := (x 1).val
    refine ⟨(x 0).val + b, b, ?_⟩; rw [← e, valEq x h, mul_pow, pow_add]; ring
  · rintro ⟨a, b, h⟩
    have per : t ^ (ord i 0) = 1 := by unfold t; rw [← head0 i, ← powVal, period, readOne]
    let m := ord i 0 - 1
    have inv : t ^ m * t = 1 := by
      rw [← pow_succ,
        show m + 1 = ord i 0 from Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne _))]
      exact per
    have second : t + 1 = t ^ m * (t * (t + 1)) := by rw [← mul_assoc, inv, one_mul]
    let y : Group i := fun j =>
      if j = 0 then ((a + m * b : ℕ) : ZMod (ord i j))
      else if j = 1 then (b : ZMod (ord i j)) else 0
    have tail : drop i y = 0 := by funext j; fin_cases j <;> rfl
    have red (j : J) (k : ℕ) :
      (readW i (gen j)) ^ ((k : ZMod (ord i j)).val) = (readW i (gen j)) ^ k := by
      rw [ZMod.val_natCast]
      have pp : (readW i (gen j)) ^ (ord i j) = 1 := by rw [← powVal, period, readOne]
      calc
        _ =
            (readW i (gen j)) ^ (k % ord i j) *
              ((readW i (gen j)) ^ (ord i j)) ^ (k / ord i j) :=
          by rw [pp, one_pow, mul_one]
        _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have red0 (k : ℕ) : t ^ ((k : ZMod (ord i 0)).val) = t ^ k := by
      simpa only [head0, t] using red 0 k
    have red1 (k : ℕ) : (t * (t + 1)) ^ ((k : ZMod (ord i 1)).val) = (t * (t + 1)) ^ k :=
      by simpa only [head1, t] using red 1 k
    have ey : ev i y = u.val := by
      rw [valEq _ tail]
      change
        t ^ (((a + m * b : ℕ) : ZMod (ord i 0)).val) *
            (t * (t + 1)) ^ ((b : ZMod (ord i 1)).val) =
          _
      rw [red0, red1, h]
      change t ^ (a + m * b) * (t * (t + 1)) ^ b = t ^ a * (t + 1) ^ b
      conv_rhs => rw [second, mul_pow]
      rw [pow_add, pow_mul, mul_assoc]
    change drop i x = 0; rw [inj i (e.trans ey.symm)]; exact tail

private def n (i : I) (j : Fin 4) : ℕ :=
  ord i (keep j)

private lemma orderDiv (i k : I) (hik : i ≤ k) (j : J) : ord i j ∣ ord k j :=
  (by decide +kernel : ∀ i k : I, i ≤ k → ∀ j : J, ord i j ∣ ord k j) i k hik j

private noncomputable def reduceQ (i k : I) (h : i ≤ k) : R k →+* R i :=
  AdjoinRoot.lift (AdjoinRoot.of _) (AdjoinRoot.root _)
    (by
      rw [← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq,
        AdjoinRoot.mk_eq_zero]
      exact pow_dvd_pow _ (Nat.succ_le_succ h))

private lemma reduceMk (i k : I) (h : i ≤ k) (p : Pol) :
    reduceQ i k h (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ p := by
  unfold reduceQ
  rw [AdjoinRoot.lift_mk, ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]

private def red (i k : I) (h : i ≤ k) (y : Group k) : Group i := fun j =>
  ZMod.castHom (orderDiv i k h j) _ (y j)

private def shrink (i k : I) (h : i ≤ k) : Ray k →+ Ray i
    where
  toFun y j := ZMod.castHom (orderDiv i k h (keep j)) _ (y j)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

private lemma castVal (i k : I) (h : i ≤ k) (x : Group k) (j : J) :
    (red i k h x j).val = (x j).val % ord i j := by
  change (ZMod.cast (x j) : ZMod (ord i j)).val = _
  rw [ZMod.cast_eq_val, ZMod.val_natCast]

private lemma redEv (i k : I) (h : i ≤ k) (x : Group k) :
    reduceQ i k h (ev k x) = ev i (red i k h x) := by
  unfold ev; rw [map_prod]; apply prod_congr rfl; intro j _
  rw [map_pow,
    show reduceQ i k h (readW k (gen j)) = readW i (gen j) from reduceMk _ _ _ _,
    castVal]
  let z := readW i (gen j)
  have per : z ^ (ord i j) = 1 := by
    change (readW i (gen j)) ^ _ = 1
    rw [← powVal, period, readOne]
  symm
  calc
    z ^ ((x j).val % ord i j) =
        z ^ ((x j).val % ord i j) * (z ^ (ord i j)) ^ ((x j).val / ord i j) :=
      by rw [per, one_pow, mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

private lemma rayRed (i k : I) (h : i ≤ k) (u : (R k)ˣ) :
    quotient i (Additive.ofMul (Units.map (reduceQ i k h).toMonoidHom u)) =
      shrink i k h (quotient k (Additive.ofMul u)) := by
  obtain ⟨x, rfl⟩ := full k u
  have e : Units.map (reduceQ i k h).toMonoidHom (unit k x) = unit i (red i k h x) :=
    Units.ext (redEv ..)
  have eq (m : I) (y : Group m) : quotient m (Additive.ofMul (unit m y)) = drop m y := by
    change drop m ((iso m).symm ((iso m) y)) = _; rw [AddEquiv.symm_apply_apply]
  rw [e, eq, eq]; rfl

private abbrev W :=
  Fin 4 → ZMod 4

private def compatible (i : I) (w : W) : Prop :=
  ∀ j : Fin 4, n i j • w j = 0

private instance instCompat (i : I) (w : W) : Decidable (compatible i w) := by
  unfold compatible; infer_instance

private def chi (i : I) (w : W) (h : compatible i w) : Ray i →+ ZMod 4
    where
  toFun x := ∑ j : Fin 4, (x j).val • w j
  map_zero' := by simp
  map_add' x
    y := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro j _; rw [← add_nsmul]
    change ((x j + y j).val) • w j = _; rw [ZMod.val_add]; let v := (x j).val + (y j).val
    calc
      (v % n i j) • w j = (v % n i j) • w j + (v / n i j) • ((n i j) • w j) := by
        rw [h j, nsmul_zero, add_zero]
      _ = _ := by rw [smul_smul, ← add_nsmul, Nat.mul_comm (v / n i j), Nat.mod_add_div]

private def weights (i : I) (f : Ray i →+ ZMod 4) : W := fun j => f (Pi.single j 1)

private lemma compat (i : I) (f : Ray i →+ ZMod 4) : compatible i (weights i f) := by
  intro j; unfold weights
  rw [← map_nsmul, ← Pi.single_smul,
    show n i j • (1 : ZMod (ord i (keep j))) = 0 by simp [n], Pi.single_zero, map_zero]

private lemma characterize (i : I) (f : Ray i →+ ZMod 4) :
    f = chi i (weights i f) (compat i f) := by
  apply AddMonoidHom.ext; intro x
  change f x = ∑ j : Fin 4, (x j).val • f (Pi.single j 1)
  simp_rw [← map_nsmul, ← Pi.single_smul, nsmul_one, ZMod.natCast_zmod_val, ← map_sum]
  congr 1; funext j; simp

private lemma wChi (i : I) (w : W) (h : compatible i w) : weights i (chi i w h) = w := by
  funext j; change (∑ k : Fin 4, (((Pi.single j 1 : Ray i)) k).val • w k) = w j
  rw [sum_eq_single j]
  · rw [Pi.single_eq_same]; by_cases a : n i j = 1
    · have z := h j; rw [a, one_smul] at z; rw [z, nsmul_zero]
    · have ne : NeZero (ord i (keep j)) := inferInstance
      rw [ZMod.val_one'' (by unfold n at a; omega), one_smul]
  · intro k _ hk; rw [Pi.single_eq_of_ne hk, ZMod.val_zero, zero_smul]
  · simp

private lemma singleRed (i : I) (j : Fin 4) :
    shrink i 6 (Fin.le_last i) (Pi.single j 1) = Pi.single j 1 := by
  funext k; by_cases h : k = j
  · subst k
    change
      ZMod.castHom (orderDiv i 6 (Fin.le_last i) (keep j)) _
          (((Pi.single j 1 : Ray 6)) j) =
        _
    rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
  · change
      ZMod.castHom (orderDiv i 6 (Fin.le_last i) (keep k)) _
          (((Pi.single j 1 : Ray 6)) k) =
        _
    rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

private lemma descend (f : Ray 6 →+ ZMod 4) (i : I) :
    (∃ g : Ray i →+ ZMod 4, f = g.comp (shrink i 6 (Fin.le_last i))) ↔
      compatible i (weights 6 f) := by
  constructor
  · rintro ⟨g, rfl⟩
    have e : weights 6 (g.comp (shrink i 6 (Fin.le_last i))) = weights i g := by
      funext j
      change g (shrink i 6 _ (Pi.single j 1)) = _; rw [singleRed]; rfl
    rw [e]; exact compat i g
  · intro h; let g := chi i (weights 6 f) h; refine ⟨g, ?_⟩
    let f' := g.comp (shrink i 6 (Fin.le_last i))
    have e : weights 6 f' = weights 6 f := by
      funext j
      change g (shrink i 6 _ (Pi.single j 1)) = _; rw [singleRed]
      exact congrFun (wChi i _ h) j
    change f = f'; apply AddMonoidHom.ext; intro x
    have a := DFunLike.congr_fun (characterize 6 f) x
    have b := DFunLike.congr_fun (characterize 6 f') x; apply a.trans
    apply Eq.trans _ b.symm
    change (∑ j, (x j).val • weights 6 f j) = (∑ j, (x j).val • weights 6 f' j); rw [e]

private def conductor (w : W) : ℕ :=
  if w = 0 then 0
  else ((List.finRange 7).find? (fun i => decide (compatible i w))).map r |>.getD 8

private def chars : Finset W :=
  univ.filter (compatible 6)

private lemma conduct :
    ∀ w : W,
      w ∈ chars →
        (conductor w = 0 ↔ w = 0) ∧ (∀ i : I, conductor w ≤ r i ↔ compatible i w) :=
  by decide +kernel

private lemma counts :
    ∀ j : Fin 8,
      (chars.filter (fun w => conductor w = j.val)).card =
        (![1, 0, 0, 0, 3, 0, 12, 48] : Fin 8 → ℕ) j :=
  by decide +kernel

private def size (j : Fin 8) : ℕ :=
  (![1, 1, 1, 1, 4, 4, 16, 64] : Fin 8 → ℕ) j

private lemma cardinal (i : I) : Nat.card (Ray i) = size i.succ := by
  rw [Nat.card_pi]
  simp only [Nat.card_zmod]
  exact (by decide +kernel : ∀ i : I, (∏ j : Fin 4, ord i (keep j)) = size i.succ) i

private lemma census :
    ∀ i : I,
      ((1 : ℤ) - size i.succ +
            ∑ j ∈ range (r i),
              ((j + 1 : ℕ) : ℤ) *
                ((size (Fin.ofNat 8 (j + 1)) : ℤ) - (size (Fin.ofNat 8 j) : ℤ)),
          3 * size i.succ) =
        (![(0, 3), (0, 3), (0, 3), (9, 12), (9, 12), (69, 48), (357, 192)] : I → ℤ × ℕ)
          i :=
  by decide +kernel

private lemma outOrd :
    ∀ i : I,
      ∀ j : Fin 4,
        n i j =
          (![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![2, 2, 1, 1], ![2, 2, 1, 1],
                ![2, 2, 2, 2], ![4, 4, 2, 2]] :
              I → Fin 4 → ℕ)
            i j :=
  by decide +kernel

/--
**Conductor jumps when all rational places split.** Put $P=t^2+t+1$ over $\mathbf F_2$. For
$1\le r\le7$ form $G_r=(\mathbf F_2[t]/P^r)^\times/\langle t,t+1\rangle$. Let $G_0$ be
trivial. Infinity and both finite rational places are required to split. For a character of
$G_r$, its conductor exponent is the least $s$ such that it factors through reduction to
$G_s$.

The groups are trivial through $r=3$. For $r=4,5$ they are $C_2^2$, for $r=6$ the group is
$C_2^4$, and for $r=7$ it is $C_2^2\oplus C_4^2$. At level seven there are three nontrivial
characters of conductor exponent four, twelve of exponent six and forty-eight of exponent
seven; no others occur. In particular level five adds no new characters. With
$g_r=1-|G_r|+\sum_{s=1}^r s(|G_s|-|G_{s-1}|)$ and $N_r=3|G_r|$, the values of $(g_r, N_r)$
are $(9, 12)$ at both levels four and five, $(69, 48)$ at six, and $(357, 192)$ at seven.
Reading $g_r$ and $N_r$ as the genus and the number of rational places of the corresponding
class field is derived here, from the conductor–discriminant formula and the fact that
$\infty$, $t$ and $t+1$ are all the degree-one places of $\mathbf F_2(t)$; the Lean statement
proves only the values. The finite unit quotients and the
conductor sums are the statement; no class-field existence theorem is being reproved.

Source: Kristin Lauter and Michael Zieve, [Using class field theory to construct curves with many points](https://swc-math.github.io/aws/2000/00LZPD.pdf#page=2), §1, p. 2, the ray-class theorem and the splitting-place construction. The quadratic-prime tower and its conductor filtration are computed here.
-/
public theorem conductor_jumps_for_quadratic_prime_ray_quotients_over_two_elements :
    let P : Polynomial (ZMod 2) := X ^ 2 + X + 1
    ∃ o : Fin 7 → Fin 4 → ℕ,
      (∀ i j,
          o i j =
            (![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![2, 2, 1, 1], ![2, 2, 1, 1],
                  ![2, 2, 2, 2], ![4, 4, 2, 2]] :
                Fin 7 → Fin 4 → ℕ)
              i j) ∧
        let R (i : Fin 7) := AdjoinRoot (P ^ (i.val + 1))
        let G (i : Fin 7) := ∀ j : Fin 4, ZMod (o i j)
        ∃ π : (i : Fin 7) → Additive (R i)ˣ →+ G i,
          (∀ i : Fin 7,
              Function.Surjective (π i) ∧
                ∀ u : (R i)ˣ,
                  π i (Additive.ofMul u) = 0 ↔
                    ∃ a b : ℕ,
                      u.val =
                        (AdjoinRoot.root (P ^ (i.val + 1))) ^ a *
                          (AdjoinRoot.root (P ^ (i.val + 1)) + 1) ^ b) ∧
            ∃ red : (i : Fin 7) → G 6 →+ G i,
              (∀ i : Fin 7,
                  ∃ f : R 6 →+* R i,
                    (∀ p : Polynomial (ZMod 2),
                        f (AdjoinRoot.mk (P ^ (6 + 1 : ℕ)) p) =
                          AdjoinRoot.mk (P ^ (i.val + 1)) p) ∧
                      ∀ u : (R 6)ˣ,
                        π i (Additive.ofMul (Units.map f.toMonoidHom u)) =
                          red i (π 6 (Additive.ofMul u))) ∧
                ∃ (W : Finset (Fin 4 → ZMod 4)) (χ : W → (G 6 →+ ZMod 4)) (c :
                  (Fin 4 → ZMod 4) → ℕ),
                  Function.Bijective χ ∧
                    (∀ w : W,
                        (c w = 0 ↔ χ w = 0) ∧
                          ∀ i : Fin 7,
                            c w ≤ i.val + 1 ↔ ∃ h : G i →+ ZMod 4, χ w = h.comp (red i)) ∧
                      (∀ j : Fin 8,
                          (W.filter (fun w => c w = j.val)).card =
                            (![1, 0, 0, 0, 3, 0, 12, 48] : Fin 8 → ℕ) j) ∧
                        (let d (j : Fin 8) : ℕ :=
                          (![1, 1, 1, 1, 4, 4, 16, 64] : Fin 8 → ℕ) j
                        ∀ i : Fin 7,
                          Nat.card (G i) = d i.succ ∧
                            ((1 : ℤ) - d i.succ +
                                  ∑ j ∈ range (i.val + 1),
                                    ((j + 1 : ℕ) : ℤ) *
                                      ((d (Fin.ofNat 8 (j + 1)) : ℤ) -
                                        (d (Fin.ofNat 8 j) : ℤ)),
                                3 * d i.succ) =
                              (![(0, 3), (0, 3), (0, 3), (9, 12), (9, 12), (69, 48),
                                    (357, 192)] :
                                  Fin 7 → ℤ × ℕ)
                                i) := by
  intro P; refine ⟨n, outOrd, ?_⟩; intro R G
  refine
    ⟨quotient, fun i => ⟨(dropOnto i).comp (iso i).symm.surjective, kerEq i⟩, fun i =>
      shrink i 6 (Fin.le_last i), fun i =>
      ⟨reduceQ i 6 (Fin.le_last i), reduceMk i 6 (Fin.le_last i),
        rayRed i 6 (Fin.le_last i)⟩,
      ?_⟩
  let character (w : chars) : Ray 6 →+ ZMod 4 := chi 6 w.val (mem_filter.mp w.property).2
  refine ⟨chars, character, conductor, ⟨?_, ?_⟩, ?_, counts, ?_⟩
  · intro x y h; apply Subtype.ext
    exact (wChi _ _ _).symm.trans ((congrArg (weights 6) h).trans (wChi _ _ _))
  · intro f
    refine
      ⟨⟨weights 6 f, mem_filter.mpr ⟨mem_univ _, compat 6 f⟩⟩, (characterize _ f).symm⟩
  · intro w; have wv : weights 6 (character w) = w.val := wChi _ _ _
    refine ⟨(conduct w w.property).1.trans ?_, ?_⟩
    · constructor
      · intro h; apply AddMonoidHom.ext; intro x
        change (∑ j : Fin 4, (x j).val • w.val j) = 0; rw [h]; simp
      · intro h; rw [← wv, h]; rfl
    · intro i; have d := descend (character w) i; rw [wv] at d
      exact ((conduct w w.property).2 i).trans d.symm
  · intro d i; exact ⟨cardinal i, census i⟩


end WildQuadraticRayQuotients
