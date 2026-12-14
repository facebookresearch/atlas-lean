/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Local divisibility of homogeneous alternants
-/
namespace ProjectiveAlternantDivisors
open Finset
private def tri (c : ℕ) : ℕ :=
  c.choose 2

private def least (n m : ℕ) :=
  m * tri (n / m) + (n % m) * (n / m)

private lemma tri_id (c : ℕ) : 2 * (tri c : ℤ) = (c : ℤ) * ((c : ℤ) - 1) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    unfold tri at *; rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast; linear_combination ih

private lemma excess (x q : ℕ) : 0 ≤ ((x : ℤ) - q) * ((x : ℤ) - q - 1) := by
  rcases le_or_gt x q with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

private lemma balanced {α : Type*} [Fintype α] (n m : ℕ) (_hm : 0 < m) (c : α → ℕ)
    (sz : Fintype.card α = m) (tot : ∑ i, c i = n) :
    least n m ≤ ∑ i, tri (c i) ∧
      ((∑ i, tri (c i)) = least n m ↔ ∀ i, c i = n / m ∨ c i = n / m + 1) := by
  let q := n / m; let r := n % m
  have div : n = m * q + r := (Nat.div_add_mod n m).symm
  have localId (i : α) :
    ((c i : ℤ) - q) * ((c i : ℤ) - q - 1) =
      2 * (tri (c i) : ℤ) - 2 * (q : ℤ) * c i + (q : ℤ) * ((q : ℤ) + 1) :=
    by linear_combination -(tri_id (c i))
  have sumval :
    (∑ i, ((c i : ℤ) - q) * ((c i : ℤ) - q - 1)) =
      2 * ((∑ i, tri (c i) : ℕ) : ℤ) - 2 * least n m := by
    simp only [localId, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      sz, nsmul_eq_mul, Nat.cast_sum]
    rw [show (∑ i, (c i : ℤ)) = (n : ℤ) by
    exact_mod_cast tot]; unfold least
    change _ = _ - 2 * ((m * tri q + r * q : ℕ) : ℤ); push_cast
    have v : (n : ℤ) = m * (q : ℤ) + r := by exact_mod_cast div
    rw [v]; linear_combination (m : ℤ) * (tri_id q)
  have non := Finset.sum_nonneg (s := univ) (fun i _ => excess (c i) q)
  rw [sumval] at non; constructor
  · omega
  · constructor
    · intro h i
      have zero : ∑ i, ((c i : ℤ) - q) * ((c i : ℤ) - q - 1) = 0 := by
        rw [sumval, h]
        ring
      have z :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => excess (c i) q)).mp zero i
          (mem_univ _)
      rcases mul_eq_zero.mp z with h | h <;> omega
    · intro h
      have z : ∑ i, ((c i : ℤ) - q) * ((c i : ℤ) - q - 1) = 0 :=
        sum_eq_zero fun i _ => by
          rcases h i with v | v <;> rw [v] <;> push_cast <;> dsimp [q] <;> ring
      omega

private def wedge (a b : ℤ × ℤ) : ℤ :=
  b.1 * a.2 - a.1 * b.2

private def pts (p i : ℕ) : ℤ × ℤ :=
  let k := i / (p + 1)
  let r := i % (p + 1)
  if r = p then (1, p * k) else (r + p * k, 1)

private def m (p k : ℕ) : ℕ :=
  (p + 1) * p ^ k

private def congrP (p k : ℕ) (x y : ℤ × ℤ) : Prop :=
  ((p ^ (k + 1) : ℕ) : ℤ) ∣ wedge x y

private lemma axes (p i : ℕ) : IsCoprime (pts p i).1 (pts p i).2 := by
  unfold pts; dsimp only; split
  · exact isCoprime_one_left
  · exact isCoprime_one_right

private lemma wedgeRel (d : ℤ) {x y z : ℤ × ℤ} (hy : IsCoprime y.1 y.2)
    (e : d ∣ wedge x y) (f : d ∣ wedge y z) : d ∣ wedge x z := by
  obtain ⟨a, b, eq⟩ := hy; obtain ⟨s, hs⟩ := e; obtain ⟨t, ht⟩ := f; unfold wedge at *
  refine ⟨s * (a * z.1 + b * z.2) + t * (a * x.1 + b * x.2), ?_⟩
  linear_combination
    (a * z.1 + b * z.2) * hs + (a * x.1 + b * x.2) * ht - (z.1 * x.2 - x.1 * z.2) * eq

private lemma symW (d : ℤ) (x y : ℤ × ℤ) : d ∣ wedge y x ↔ d ∣ wedge x y := by
  rw [show wedge y x = -wedge x y by unfold wedge; ring, dvd_neg]

private lemma digits (M K i j : ℕ) :
    i % (M * K) = j % (M * K) ↔ i % M = j % M ∧ (i / M) % K = (j / M) % K := by
  constructor
  · intro h
    exact
      ⟨by simpa only [Nat.mod_mul_right_mod] using congrArg (· % M) h, by
        simpa only [Nat.mod_mul_right_div_self] using congrArg (· / M) h⟩
  · rintro ⟨a, b⟩; rw [Nat.mod_mul, Nat.mod_mul, a, b]

private lemma congrPts {p : ℕ} (hp : p.Prime) (k i j : ℕ) :
    congrP p k (pts p i) (pts p j) ↔ i % m p k = j % m p k := by
  let M := p + 1; let a := i % M; let b := j % M; let x := i / M; let y := j / M
  have ha : a < M := Nat.mod_lt _ (Nat.succ_pos p)
  have hb : b < M := Nat.mod_lt _ (Nat.succ_pos p)
  have cn : i % m p k = j % m p k ↔ a = b ∧ ((p ^ k : ℕ) : ℤ) ∣ ((y : ℤ) - x) :=
    (digits M (p ^ k) i j).trans (and_congr_right fun _ => Nat.modEq_iff_dvd)
  rw [cn]; unfold congrP
  change
    _ ∣
        wedge (if a = p then (1, (p : ℤ) * x) else ((a : ℤ) + p * x, 1))
          (if b = p then (1, (p : ℤ) * y) else ((b : ℤ) + p * y, 1)) ↔
      _
  have pp : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have can (d : ℤ) : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (p : ℤ) * d ↔ ((p ^ k : ℕ) : ℤ) ∣ d := by
    rw [pow_succ', Nat.cast_mul]
    exact ⟨Int.dvd_of_mul_dvd_mul_left pp, fun h => mul_dvd_mul_left _ h⟩
  have red (z : ℤ) (h : ((p ^ (k + 1) : ℕ) : ℤ) ∣ z) : (p : ℤ) ∣ z :=
    (Int.natCast_dvd_natCast.mpr (dvd_pow_self _ (Nat.succ_ne_zero k))).trans h
  by_cases ea : a = p <;> by_cases eb : b = p
  · simp only [ea, eb, ite_true, true_and, wedge, one_mul]
    rw [← mul_sub, show (x : ℤ) - y = -(y - x) by ring, mul_neg, dvd_neg, can]
  · simp only [ea, ite_true, eb, ite_false, wedge, one_mul]; have ne : p ≠ b := Ne.symm eb
    refine ⟨fun h => ?_, fun e => (ne e.1).elim⟩; exfalso; have e := red _ h
    have d : (p : ℤ) ∣ ((b : ℤ) + p * y) * (p * x) :=
      dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have o : (p : ℤ) ∣ 1 := by convert dvd_sub d e using 1; ring
    exact hp.not_dvd_one (by exact_mod_cast o)
  · simp only [eb, ite_true, ea, ite_false, wedge, one_mul]; have ne : a ≠ p := ea
    constructor
    · intro h; exfalso; have e := red _ h
      have d : (p : ℤ) ∣ ((a : ℤ) + p * x) * (p * y) :=
        dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      have o : (p : ℤ) ∣ 1 := by convert dvd_add e d using 1; ring
      exact hp.not_dvd_one (by exact_mod_cast o)
    · rintro ⟨e, _⟩; exact e.elim
  · simp only [ea, eb, ite_false, wedge, mul_one]; constructor
    · intro h; have e := red _ h
      have d : (p : ℤ) ∣ ((b : ℤ) - a) := by
        obtain ⟨z, hz⟩ := e
        exact ⟨z - y + x, by linear_combination hz⟩
      have eq : a = b := by
        have q := Nat.modEq_iff_dvd.mpr d; change a % p = b % p at q
        rwa [Nat.mod_eq_of_lt (by dsimp [M] at ha; omega),
          Nat.mod_eq_of_lt (by dsimp [M] at hb; omega)] at q
      refine ⟨eq, (can _).mp ?_⟩; convert h using 1; rw [eq]; ring
    · rintro ⟨e, h⟩; rw [e]; convert (can _).mpr h using 1; ring

private lemma solveMod {p : ℕ} (hp : p.Prime) (k : ℕ) {b : ℤ} (hb : ¬(p : ℤ) ∣ b)
    (a : ℤ) : ∃ r : ℕ, r < p ^ k ∧ ((p ^ k : ℕ) : ℤ) ∣ (b * r - a) := by
  have hi : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
  have co : IsCoprime ((p : ℤ) ^ k) b := (hi.coprime_iff_not_dvd.mpr hb).pow_left
  obtain ⟨u, v, h⟩ := co; let d : ℤ := p ^ k
  have pos : 0 < d := by dsimp [d]; exact_mod_cast pow_pos hp.pos k
  let r : ℤ := v * a % d; have h0 : 0 ≤ r := Int.emod_nonneg _ pos.ne'
  have h1 : r < d := Int.emod_lt_of_pos _ pos
  refine
    ⟨r.toNat, by
      exact_mod_cast (show (r.toNat : ℤ) < (p : ℤ) ^ k by rwa [Int.toNat_of_nonneg h0]),
      ?_⟩
  push_cast; rw [Int.toNat_of_nonneg h0]; refine ⟨-u * a - b * (v * a / d), ?_⟩
  have rem := Int.emod_add_mul_ediv (v * a) d; change r + d * (v * a / d) = v * a at rem
  change _ = d * _; change u * d + v * b = 1 at h; linear_combination b * rem + a * h

private lemma represented {p : ℕ} (hp : p.Prime) (k : ℕ) (x : ℤ × ℤ)
    (primitive : IsCoprime x.1 x.2) : ∃ i : Fin (m p k), congrP p k x (pts p i.val) := by
  let M := p + 1; have pm : 0 < M := Nat.succ_pos _; have pp := hp.pos
  have coord (a b : ℕ) (ha : a < M) (hb : b < p ^ k) : a + M * b < m p k := by
    dsimp [m, M] at *
    nlinarith [Nat.mul_le_mul_left (p + 1) (show b + 1 ≤ p ^ k by omega)]
  have form (a b : ℕ) (ha : a < M) :
    pts p (a + M * b) = if a = p then (1, (p : ℤ) * b) else ((a : ℤ) + p * b, 1) := by
    simp only [pts, ← show M = p + 1 from rfl, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ pm, Nat.div_eq_of_lt ha, zero_add]
  by_cases h : (p : ℤ) ∣ x.2
  · have na : ¬(p : ℤ) ∣ x.1 := by
      intro d; obtain ⟨a, b, e⟩ := primitive
      have u : (p : ℤ) ∣ 1 := e ▸ dvd_add (d.mul_left a) (h.mul_left b)
      exact hp.not_dvd_one (by exact_mod_cast u)
    obtain ⟨z, hz⟩ := h; obtain ⟨j, hj, d⟩ := solveMod hp k na z
    refine ⟨⟨p + M * j, coord _ _ (Nat.lt_succ_self p) hj⟩, ?_⟩
    change _ ∣ wedge x (pts p (p + M * j))
    rw [form _ _ (Nat.lt_succ_self p), ite_eq_left rfl]; obtain ⟨c, hc⟩ := d
    refine ⟨-c, ?_⟩; unfold wedge; dsimp only; rw [hz, pow_succ', Nat.cast_mul]
    linear_combination -(p : ℤ) * hc
  · obtain ⟨r, hr, d⟩ := solveMod hp (k + 1) h x.1; let a := r % p; let b := r / p
    have ha : a < p := Nat.mod_lt _ pp
    have hb : b < p ^ k := by
      apply (Nat.div_lt_iff_lt_mul pp).mpr
      simpa only [pow_succ] using hr
    have ar : a + (p * b) = r := Nat.mod_add_div r p
    have ha' : a < M := Nat.lt_succ_of_lt ha; refine ⟨⟨a + M * b, coord _ _ ha' hb⟩, ?_⟩
    change _ ∣ wedge x (pts p (a + M * b)); rw [form _ _ ha', ite_eq_right ha.ne]
    simp only [wedge, mul_one]; rw [← Nat.cast_mul, ← Nat.cast_add, ar, mul_comm]; exact d

private noncomputable def cls {p : ℕ} (hp : p.Prime) (k : ℕ) (x : ℤ × ℤ)
    (hx : IsCoprime x.1 x.2) : Fin (m p k) :=
  (represented hp k x hx).choose

private lemma cls_spec {p : ℕ} (hp : p.Prime) (k : ℕ) {x y : ℤ × ℤ}
    (hx : IsCoprime x.1 x.2) (hy : IsCoprime y.1 y.2) :
    cls hp k x hx = cls hp k y hy ↔ congrP p k x y := by
  let i := cls hp k x hx; let j := cls hp k y hy
  have h : congrP p k x (pts p i) := (represented hp k x hx).choose_spec
  have f : congrP p k y (pts p j) := (represented hp k y hy).choose_spec
  change i = j ↔ _; constructor
  · intro e; rw [← e] at f; exact wedgeRel _ (axes p i) h ((symW _ _ _).mpr f)
  · intro d; have z := wedgeRel _ hx ((symW _ _ _).mpr h) (wedgeRel _ hy d f)
    have q := (congrPts hp k i j).mp z; apply Fin.ext
    simpa only [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using q

private lemma cls_pts {p : ℕ} (hp : p.Prime) (k i : ℕ) :
    (cls hp k (pts p i) (axes p i)).val = i % m p k := by
  let z := cls hp k (pts p i) (axes p i)
  have h : congrP p k (pts p i) (pts p z) :=
    (represented hp k (pts p i) (axes p i)).choose_spec
  have q := (congrPts hp k i z).mp h; exact (Nat.mod_eq_of_lt z.isLt).symm.trans q.symm

private lemma upperPairs {α : Type*} [LinearOrder α] (s : Finset α) :
    (∑ i ∈ s, (s.filter (i < ·)).card) = tri s.card := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha, sum_insert ha]
    simp only [tri, Nat.choose_succ_succ, Nat.choose_one_right] at ih ⊢
    have c (i : α) :
      ((insert a s).filter (i < ·)).card =
        (s.filter (i < ·)).card + if i < a then 1 else 0 := by
      by_cases h : i < a <;>
        simp [filter_insert, h,
          show a ∉ s.filter (i < ·) from fun z => ha (mem_filter.mp z).1]
    simp_rw [c]
    simp only [lt_irrefl, ite_false, add_zero, sum_add_distrib, ih, sum_boole]
    have split := card_filter_add_card_filter_not (s := s) (a < ·)
    have e : (s.filter fun i => ¬(a < i)) = s.filter (· < a) :=
      filter_congr fun i hi => by
        have ne : i ≠ a := ne_of_mem_of_not_mem hi ha
        exact not_lt_iff_eq_or_lt.trans (or_iff_right (Ne.symm ne))
    rw [e] at split
    change
      (s.filter (a < ·)).card + (s.card.choose 2 + (s.filter (· < a)).card) =
        s.card + s.card.choose 2
    omega

private def occupancy {n : ℕ} {β : Type*} [DecidableEq β] (f : Fin n → β) (j : β) : ℕ :=
  (univ.filter (fun i => f i = j)).card

private lemma collisionSum {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (f : Fin n → β) :
    (∑ i, ∑ j ∈ Ioi i, if f i = f j then 1 else 0) = ∑ q, tri (occupancy f q) := by
  have eq (q : β) :
    tri (occupancy f q) =
      ∑ i ∈ (univ.filter fun i => f i = q), ∑ j ∈ Ioi i, if f j = q then 1 else 0 := by
    rw [occupancy, ← upperPairs]; apply sum_congr rfl; intro i _; rw [sum_boole]
    congr 1; ext j; simp [and_comm]
  have eq' (q : β) :
    tri (occupancy f q) =
      ∑ i ∈ (univ.filter fun i => f i = q), ∑ j ∈ Ioi i, if f i = f j then 1 else 0 := by
    rw [eq]; apply sum_congr rfl; intro i hi; rw [(mem_filter.mp hi).2]
    simp only [eq_comm]
  simp_rw [eq']; symm; exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

private noncomputable abbrev detN {n : ℕ} (v : Fin n → ℤ × ℤ) : ℕ :=
  (Matrix.projVandermonde (fun i => (v i).1) (fun i => (v i).2)).det.natAbs

private lemma prodFac {ι : Type*} (s : Finset ι) (f : ι → ℕ) (ne : ∀ i ∈ s, f i ≠ 0)
    (p : ℕ) : (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, (f i).factorization p := by
  classical
    induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha,
      Nat.factorization_mul (ne a (mem_insert_self ..))
        (prod_ne_zero_iff.mpr (fun i hi => ne i (mem_insert_of_mem hi))),
      Finsupp.add_apply, ih (fun i hi => ne i (mem_insert_of_mem hi))]

private lemma tied {n : ℕ} (v : Fin n → ℤ × ℤ) :
    detN v = ∏ i, ∏ j ∈ Ioi i, (wedge (v i) (v j)).natAbs := by
  have absProd (t : Finset (Fin n)) (f : Fin n → ℤ) :
    (∏ i ∈ t, f i).natAbs = ∏ i ∈ t, (f i).natAbs := by
    classical
      induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [prod_insert ha, prod_insert ha, Int.natAbs_mul, ih]
  simp only [detN, Matrix.det_projVandermonde, absProd, wedge]

private lemma detPos {n : ℕ} (v : Fin n → ℤ × ℤ)
    (dist : ∀ i j, i < j → wedge (v i) (v j) ≠ 0) : detN v ≠ 0 := by
  rw [tied v]
  exact
    prod_ne_zero_iff.mpr fun i _ =>
      prod_ne_zero_iff.mpr fun j hj => Int.natAbs_ne_zero.mpr (dist i j (mem_Ioi.mp hj))

private lemma detV {n p : ℕ} (v : Fin n → ℤ × ℤ)
    (dist : ∀ i j, i < j → wedge (v i) (v j) ≠ 0) :
    (detN v).factorization p =
      ∑ i, ∑ j ∈ Ioi i, (wedge (v i) (v j)).natAbs.factorization p := by
  rw [tied v, prodFac]; swap
  · intro i _
    exact
      prod_ne_zero_iff.mpr fun j hj => Int.natAbs_ne_zero.mpr (dist i j (mem_Ioi.mp hj))
  apply sum_congr rfl; intro i _; apply prodFac; intro j hj
  exact Int.natAbs_ne_zero.mpr (dist i j (mem_Ioi.mp hj))

private def bound {n : ℕ} (v : Fin n → ℤ × ℤ) (p : ℕ) : ℕ :=
  n + ∑ i, ∑ j ∈ Ioi i, (wedge (v i) (v j)).natAbs.factorization p

private lemma enough {n : ℕ} (v : Fin n → ℤ × ℤ) (p : ℕ) {i j : Fin n} (h : i < j) :
    (wedge (v i) (v j)).natAbs.factorization p ≤ bound v p := by
  apply
    le_trans
      (Finset.single_le_sum
        (fun k _ => Nat.zero_le ((wedge (v i) (v k)).natAbs.factorization p))
        (mem_Ioi.mpr h))
  apply
    le_trans
      (Finset.single_le_sum (s := univ)
        (fun i _ => Nat.zero_le (∑ j ∈ Ioi i, (wedge (v i) (v j)).natAbs.factorization p))
        (mem_univ i))
  unfold bound; omega

private lemma indicators {p : ℕ} (hp : p.Prime) {d : ℤ} (hd : d ≠ 0) (L : ℕ)
    (h : d.natAbs.factorization p ≤ L) :
    d.natAbs.factorization p =
      ∑ k ∈ range L, if ((p ^ (k + 1) : ℕ) : ℤ) ∣ d then 1 else 0 := by
  have f : ∀ k, ((p ^ (k + 1) : ℕ) : ℤ) ∣ d ↔ k < d.natAbs.factorization p := fun k => by
    rw [Int.ofNat_dvd_left, hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hd)]
    omega
  simp_rw [f]
  rw [sum_boole,
    show
      ((range L).filter fun k => k < d.natAbs.factorization p) =
        range (d.natAbs.factorization p)
      by ext; simp; omega,
    card_range]
  rfl

private abbrev prim {n : ℕ} (v : Fin n → ℤ × ℤ) : Prop :=
  ∀ i, IsCoprime (v i).1 (v i).2

private abbrev sep {n : ℕ} (v : Fin n → ℤ × ℤ) : Prop :=
  ∀ i j, i < j → wedge (v i) (v j) ≠ 0

private noncomputable def occ {n p : ℕ} (hp : p.Prime) (k : ℕ) (v : Fin n → ℤ × ℤ)
    (h : prim v) (q : Fin (m p k)) :=
  occupancy (fun i => cls hp k (v i) (h i)) q

private noncomputable def level {n p : ℕ} (hp : p.Prime) (k : ℕ) (v : Fin n → ℤ × ℤ)
    (h : prim v) :=
  ∑ q, tri (occ hp k v h q)

private def expo (p n : ℕ) : ℕ :=
  ∑ k ∈ range n, least n (m p k)

private lemma mLarge {p : ℕ} (hp : p.Prime) (k : ℕ) : k < m p k := by
  have e : k < p ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]; have z := hp.two_le
      nlinarith [Nat.mul_le_mul_left (p ^ k) z]
  apply lt_of_lt_of_le e; unfold m; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private lemma expoLong {p n L : ℕ} (hp : p.Prime) (hn : n ≤ L) :
    expo p n = ∑ k ∈ range L, least n (m p k) := by
  apply sum_subset_zero_on_sdiff (range_mono hn) _ (fun _ _ => rfl); intro k hk
  have g := mem_sdiff.mp hk; have t := mLarge hp k
  have h : n < m p k := by simp only [mem_range] at g; omega
  simp [least, Nat.div_eq_of_lt h, tri]

private lemma levelInfo {p n : ℕ} (hp : p.Prime) (k : ℕ) (v : Fin n → ℤ × ℤ)
    (h : prim v) :
    least n (m p k) ≤ level hp k v h ∧
      (level hp k v h = least n (m p k) ↔
        ∀ q, occ hp k v h q = n / m p k ∨ occ hp k v h q = n / m p k + 1) := by
  apply balanced
  · exact Nat.zero_lt_of_lt (mLarge hp k)
  · exact Fintype.card_fin _
  · dsimp only [occ, occupancy]; rw [sum_card_fiberwise_eq_card_filter]; simp

private lemma exactLayers {p n : ℕ} (hp : p.Prime) (v : Fin n → ℤ × ℤ) (h : prim v)
    (d : sep v) (L : ℕ) (hL : bound v p ≤ L) :
    (detN v).factorization p = ∑ k ∈ range L, level hp k v h := by
  classical
  let c (k : ℕ) (i : Fin n) := cls hp k (v i) (h i)
  have e (i j : Fin n) (hij : i < j) :
    (wedge (v i) (v j)).natAbs.factorization p =
      ∑ k ∈ range L, if c k i = c k j then 1 else 0 := by
    rw [indicators hp (d _ _ hij) L ((enough _ _ hij).trans hL)]; apply sum_congr rfl
    intro k _; simp only [c, cls_spec, congrP]
  rw [detV v d]
  calc
    _ = ∑ i, ∑ j ∈ Ioi i, ∑ k ∈ range L, if c k i = c k j then 1 else 0 :=
      sum_congr rfl (fun i _ => sum_congr rfl (fun j hj => e i j (mem_Ioi.mp hj)))
    _ = ∑ i, ∑ k ∈ range L, ∑ j ∈ Ioi i, if c k i = c k j then 1 else 0 :=
      (sum_congr rfl fun i _ => sum_comm)
    _ = ∑ k ∈ range L, ∑ i, ∑ j ∈ Ioi i, if c k i = c k j then 1 else 0 := sum_comm
    _ = _ := sum_congr rfl fun k _ => collisionSum (c k)

private lemma localMinimum {p n : ℕ} (hp : p.Prime) (v : Fin n → ℤ × ℤ) (h : prim v)
    (d : sep v) :
    expo p n ≤ (detN v).factorization p ∧
      ((detN v).factorization p = expo p n ↔
        ∀ k q, occ hp k v h q = n / m p k ∨ occ hp k v h q = n / m p k + 1) := by
  have hn : n ≤ bound v p := Nat.le_add_right ..
  constructor
  · rw [exactLayers hp v h d _ le_rfl, expoLong hp hn]
    exact sum_le_sum fun k _ => (levelInfo hp k v h).1
  · constructor
    · intro eq k; let L := max (bound v p) (k + 1)
      have g : bound v p ≤ L := le_max_left ..
      rw [exactLayers hp v h d _ g, expoLong hp (hn.trans g)] at eq
      have eqk : level hp k v h = least n (m p k) := by
        by_contra ne
        have strict := lt_of_le_of_ne (levelInfo hp k v h).1 (Ne.symm ne)
        have e :=
          sum_lt_sum (s := range L) (fun j _ => (levelInfo hp j v h).1)
            ⟨k, mem_range.mpr (by dsimp [L]; omega), strict⟩
        omega
      exact (levelInfo hp k v h).2.mp eqk
    · intro b; rw [exactLayers hp v h d _ le_rfl, expoLong hp hn]
      exact sum_congr rfl fun k _ => (levelInfo hp k v h).2.mpr (b k)

private lemma ptsDistinct {p n : ℕ} (hp : p.Prime) : sep (fun i : Fin n => pts p i) := by
  intro i j lt z
  have e : congrP p n (pts p i) (pts p j) := by unfold congrP; rw [z]; exact dvd_zero _
  have h := (congrPts hp n i j).mp e
  rw [Nat.mod_eq_of_lt (i.isLt.trans (mLarge hp n)),
    Nat.mod_eq_of_lt (j.isLt.trans (mLarge hp n))] at h
  exact lt.ne (Fin.ext h)

private lemma ptsMin {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (detN (fun i : Fin n => pts p i)).factorization p = expo p n := by
  apply (localMinimum hp _ (fun i => axes p i) (ptsDistinct hp)).2.mpr; intro k q
  let M := m p k; have hM : 0 < M := Nat.zero_lt_of_lt (mLarge hp k)
  have e :
    occ hp k (fun i : Fin n => pts p i) (fun i => axes p i) q =
      ((range n).filter fun x => x ≡ q.val [MOD M]).card := by
    unfold occ occupancy
    apply card_bij (fun (i : Fin n) _ => i.val)
    · intro i hi; apply mem_filter.mpr; have h' := congrArg Fin.val (mem_filter.mp hi).2
      rw [cls_pts] at h'
      exact
        ⟨mem_range.mpr i.isLt, by
          change i.val % M = q.val % M
          rwa [Nat.mod_eq_of_lt q.isLt]⟩
    · intro i _ j _ eq; exact Fin.ext eq
    · intro j hj; obtain ⟨hn, hm⟩ := mem_filter.mp hj
      let i : Fin n := ⟨j, mem_range.mp hn⟩
      refine ⟨i, mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩, rfl⟩; rw [cls_pts]
      change j % M = q.val; change j % M = q.val % M at hm
      rwa [Nat.mod_eq_of_lt q.isLt] at hm
  rw [e, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card n hM q]
  split <;> simp [M]

private def divisor (n : ℕ) : ℕ :=
  ∏ p ∈ (range n).filter Nat.Prime, p ^ expo p n

private lemma nonzero (n : ℕ) : divisor n ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (mem_filter.mp hp).2.ne_zero

private lemma exponent {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (divisor n).factorization p = expo p n := by
  rw [divisor, prodFac _ _ (fun _ h => pow_ne_zero _ (mem_filter.mp h).2.ne_zero)]
  by_cases h : p < n
  · have mem : p ∈ (range n).filter Nat.Prime := mem_filter.mpr ⟨mem_range.mpr h, hp⟩
    rw [sum_eq_single_of_mem p mem
        (fun q hq ne => by
          rw [Nat.factorization_pow, (mem_filter.mp hq).2.factorization]
          simp [Ne.symm ne]),
      Nat.factorization_pow, hp.factorization]
    simp
  · have z : expo p n = 0 := by
      apply sum_eq_zero; intro k _
      have e : n < m p k := by unfold m; nlinarith [Nat.one_le_pow k p hp.pos]
      simp [least, Nat.div_eq_of_lt e, tri]
    rw [z]; apply sum_eq_zero; intro q hq
    have ne : q ≠ p := by have lt := mem_range.mp (mem_filter.mp hq).1; omega
    rw [Nat.factorization_pow, (mem_filter.mp hq).2.factorization]; simp [Ne.symm ne]

private lemma allDvd (n d : ℕ) :
    d ∣ divisor n ↔ ∀ v : Fin n → ℤ × ℤ, prim v → sep v → d ∣ detN v := by
  constructor
  · intro g v h e; apply g.trans
    apply (Nat.factorization_prime_le_iff_dvd (nonzero n) (detPos _ e)).mp; intro p hp
    rw [exponent hp]; exact (localMinimum hp v h e).1
  · intro g
    have h0 : d ≠ 0 := by
      intro e; subst d
      have h :=
        g (fun i : Fin n => pts 2 i) (fun i => axes _ _)
          (ptsDistinct (by decide : Nat.Prime 2))
      exact detPos _ (ptsDistinct (by decide : Nat.Prime 2)) (zero_dvd_iff.mp h)
    apply (Nat.factorization_prime_le_iff_dvd h0 (nonzero n)).mp; intro p hp
    have d1 := g (fun i : Fin n => pts p i) (fun i => axes _ _) (ptsDistinct hp)
    have f := (Nat.factorization_le_iff_dvd h0 (detPos _ (ptsDistinct hp))).mpr d1 p
    simpa only [exponent hp, ptsMin hp] using f

private lemma ctest {n p : ℕ} (hp : p.Prime) (k : ℕ) {v : Fin n → ℤ × ℤ} (hv : prim v)
    (z : ℤ × ℤ) (hz : IsCoprime z.1 z.2) :
    occ hp k v hv (cls hp k z hz) =
      (univ.filter fun i => ((p ^ (k + 1) : ℕ) : ℤ) ∣ wedge (v i) z).card := by
  classical unfold occ occupancy; apply congrArg card
  exact filter_congr fun i _ => cls_spec hp k (hv i) hz

/--
**The universal divisor of a projective Veronese alternant.** Take $n\ge2$ distinct rational
points $[a_i:b_i]$ of $\mathbf P^1$, with coprime integral coordinates for each point. Let
$D_n$ be the positive gcd, over all such choices, of
$$\left|\det\left(a_i^j b_i^{\,n-1-j}\right)_{1\le i\le n,\,0\le j<n}\right|.$$
For each prime $p$ and $k\ge1$ put $m_k=(p+1)p^{k-1}$ and write $n=q_km_k+r_k$ with $0\le
r_k<m_k$. Then
$$v_p(D_n)=\sum_{k\ge1}\left(m_k\binom{q_k}{2}+q_k r_k\right).$$
A configuration attains this minimum at $p$ exactly when, for every $k$, the numbers of
points in the individual residue classes of $\mathbf P^1(\mathbf Z/p^k\mathbf Z)$ differ by
at most one. For each fixed $p$ such a configuration exists. In particular
$D_{13}=2^{31}3^{16}5^8 7^5 11$.

Source: Jonathan Pila, [Point-counting and applications](https://swc-math.github.io/aws/2023/2023PilaNotes.pdf#page=20), Appendix, Proposition A.1, p. 19, and “An arithmetic lower bound,” p. 20. The projective fixed divisor and its local sharpness are derived here.
-/
public theorem universal_divisors_of_projective_veronese_alternants (n : ℕ)
    (_hn : 2 ≤ n) :
    let delta (x y : ℤ × ℤ) : ℤ := y.1 * x.2 - x.1 * y.2
    let D (v : Fin n → ℤ × ℤ) : ℕ :=
      (Matrix.projVandermonde (fun i => (v i).1) (fun i => (v i).2)).det.natAbs
    let primitive (v : Fin n → ℤ × ℤ) : Prop := ∀ i, IsCoprime (v i).1 (v i).2
    let distinct (v : Fin n → ℤ × ℤ) : Prop := ∀ i j, i < j → delta (v i) (v j) ≠ 0
    let M (p k : ℕ) : ℕ := (p + 1) * p ^ k
    let E (p : ℕ) : ℕ :=
      ∑ k ∈ range n, (M p k * ((n / (M p k)).choose 2) + (n % (M p k)) * (n / (M p k)))
    ∃ g : ℕ,
      0 < g ∧
        (∀ d : ℕ, d ∣ g ↔ ∀ v, primitive v → distinct v → d ∣ D v) ∧
          (∀ p : ℕ,
              p.Prime →
                g.factorization p = E p ∧
                  (∃ v, primitive v ∧ distinct v ∧ (D v).factorization p = E p) ∧
                    ∀ v,
                      primitive v →
                        distinct v →
                          ((D v).factorization p = E p ↔
                            ∀ k : ℕ,
                              ∀ z : ℤ × ℤ,
                                IsCoprime z.1 z.2 →
                                  let t :=
                                    (univ.filter
                                        (fun i =>
                                          ((p ^ (k + 1) : ℕ) : ℤ) ∣ delta (v i) z)).card
                                  t = n / M p k ∨ t = n / M p k + 1)) ∧
            (n = 13 → g = 2 ^ 31 * 3 ^ 16 * 5 ^ 8 * 7 ^ 5 * 11) := by
  intro del D pr di M E
  refine ⟨divisor n, Nat.pos_of_ne_zero (nonzero n), allDvd n, ?_, ?_⟩
  · intro p hp; have eE : E p = expo p n := by simp only [E, M, expo, least, tri, m]
    rw [eE]
    refine
      ⟨exponent hp n, ⟨fun i => pts p i, fun i => axes p i, ptsDistinct hp, ptsMin hp n⟩,
        ?_⟩
    intro v hv hd; change (detN v).factorization p = expo p n ↔ _
    rw [(localMinimum hp v hv hd).2]; constructor
    · intro h k z hz; have H := h k (cls hp k z hz); rw [ctest hp k hv z hz] at H; exact H
    · intro h k q; let z := pts p q; have primZ : IsCoprime z.1 z.2 := axes _ _
      have e : cls hp k z primZ = q := by
        apply Fin.ext
        rw [cls_pts, Nat.mod_eq_of_lt q.isLt]
      have H := h k z primZ; rw [← e, ctest hp k hv z primZ]; exact H
  · rintro rfl; decide +kernel


end ProjectiveAlternantDivisors
