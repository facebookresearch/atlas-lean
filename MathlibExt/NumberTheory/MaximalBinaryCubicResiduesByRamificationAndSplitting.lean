/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Splitting and ramification in the local binary cubic sieve
-/

namespace BinaryCubicSieve
open Finset
private abbrev V (K : Type*) :=
  Fin 4 → K

private abbrev P (K : Type*) :=
  Option K

private def xy {K : Type*} [Zero K] [One K] : P K → K × K
  | none => (1, 0)
  | some x => (x, 1)

private def ev {K : Type*} [Field K] (f : V K) (u : P K) : K :=
  let (x, y) := xy u
  f 0 * x ^ 3 + f 1 * x ^ 2 * y + f 2 * x * y ^ 2 + f 3 * y ^ 3

private def lm {K : Type*} [Field K] (s : Finset (P K)) : (V K) →ₗ[K] (↥s → K)
    where
  toFun f u := ev f u.val
  map_add' f g := by funext v; simp [ev, Pi.add_apply]; ring
  map_smul' c f := by funext v; simp [ev, Pi.smul_apply, smul_eq_mul]; ring

private def lin {K : Type*} [Field K] (u : P K) : K × K :=
  match u with
  | none => (0, 1)
  | some r => (1, -r)

private def atL {K : Type*} [Field K] (l : K × K) (u : P K) : K :=
  l.1 * (xy u).1 + l.2 * (xy u).2

private lemma van {K : Type*} [Field K] (u v : P K) : atL (lin u) v = 0 ↔ u = v := by
  cases u with
  | none => cases v <;> simp [atL, lin, xy]
  | some a =>
    cases v with
    | none => simp [atL, lin, xy]
    | some b =>
      change 1 * b + (-a) * 1 = 0 ↔ some a = some b
      rw [one_mul, mul_one, Option.some.injEq]
      constructor <;> intro h <;> linear_combination -h

private def prod3 {K : Type*} [Field K] (l m n : K × K) : V K :=
  ![l.1 * m.1 * n.1, l.1 * m.1 * n.2 + l.1 * m.2 * n.1 + l.2 * m.1 * n.1,
    l.1 * m.2 * n.2 + l.2 * m.1 * n.2 + l.2 * m.2 * n.1, l.2 * m.2 * n.2]

private lemma evProd {K : Type*} [Field K] (l m n : K × K) (u : P K) :
    ev (prod3 l m n) u = atL l u * atL m u * atL n u := by simp [ev, prod3, atL]; ring

private lemma onto {K : Type*} [Field K] (s : Finset (P K))
    (h : s.card ≤ 4) : Function.Surjective (lm s) := by
  classical
  have delta (u : ↥s) : ∃ f : V K, ∀ v : ↥s, lm s f v = if v = u then 1 else 0 := by
    let A := s.erase u.val
    have ha : A.card ≤ 3 := by dsimp [A]; rw [card_erase_of_mem u.property]; omega
    let e : ↥A ≃ Fin A.card := (Fintype.equivFinOfCardEq (Fintype.card_coe A))
    let fill : P K := if u.val = none then some 0 else none
    have diff : fill ≠ u.val := by dsimp [fill]; cases hu : u.val <;> simp
    let z (i : Fin 3) : P K :=
      if h : i.val < A.card then (e.symm ⟨i.val, h⟩).val else fill
    have neq (i : Fin 3) : z i ≠ u.val := by
      dsimp [z]; split_ifs with b
      · exact (mem_erase.mp (e.symm ⟨i.val, b⟩).property).1
      · exact diff
    have find (v : ↥s) (hv : v ≠ u) : ∃ i : Fin 3, z i = v.val := by
      let a : ↥A := ⟨v.val, mem_erase.mpr ⟨fun k => hv (Subtype.ext k), v.property⟩⟩
      have b := (e a).isLt; refine ⟨⟨(e a).val, by omega⟩, ?_⟩
      simp only [z, dite_eq_left_of_eq_true (eq_true b)]
      exact congrArg Subtype.val (e.symm_apply_apply a)
    let f := prod3 (lin (z 0)) (lin (z 1)) (lin (z 2))
    have non : ev f u.val ≠ 0 := by
      rw [evProd]
      exact
        mul_ne_zero (mul_ne_zero (mt (van ..).mp (neq 0)) (mt (van ..).mp (neq 1)))
          (mt (van ..).mp (neq 2))
    refine ⟨(ev f u.val)⁻¹ • f, ?_⟩; intro v; rw [map_smul, Pi.smul_apply, smul_eq_mul]
    change (ev f u.val)⁻¹ * ev f v.val = _; by_cases vv : v = u
    · subst v; simp [non]
    · obtain ⟨i, hi⟩ := find v vv
      have zero : ev f v.val = 0 := by
        rw [evProd, mul_eq_zero, mul_eq_zero, van, van, van]; fin_cases i
        · exact Or.inl (Or.inl hi)
        · exact Or.inl (Or.inr hi)
        · exact Or.inr hi
      simp [zero, vv]
  choose f hf using delta; intro g; refine ⟨∑ u : ↥s, g u • f u, ?_⟩; ext v; rw [map_sum]
  simp [map_smul, hf, Finset.sum_apply, smul_eq_mul]

private def zeros {K : Type*} [Field K] [Fintype K] [DecidableEq K] (f : V K) :
    Finset (P K) :=
  univ.filter fun x => ev f x = 0

private def nonzero (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset (V K) :=
  univ.erase 0

private lemma nullCount {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (s : Finset (P K)) (h : s.card ≤ 4) :
    ((nonzero K).filter fun f => s ⊆ zeros f).card + 1 = Fintype.card K ^ (4 - s.card) := by
  classical
  let A := lm s; have sur := onto s h
  have r := LinearMap.finrank_range_add_finrank_ker A
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_coe, Fintype.card_fin] at r
  have size : Nat.card A.ker = Fintype.card K ^ (4 - s.card) := by
    rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card,
      show Module.finrank K A.ker = 4 - s.card by omega]
  have test (f : V K) : s ⊆ zeros f ↔ f ∈ A.ker := by
    change _ ↔ (lm s f) = 0; constructor
    · intro m; ext v; exact (mem_filter.mp (m v.property)).2
    · intro m v hv; exact mem_filter.mpr ⟨mem_univ _, congrFun m ⟨v, hv⟩⟩
  let W : Finset (V K) := univ.filter fun f => f ∈ A.ker
  have z : 0 ∈ W := mem_filter.mpr ⟨mem_univ _, A.ker.zero_mem⟩
  have eq : (nonzero K).filter (fun f => s ⊆ zeros f) = W.erase 0 := by
    ext f
    simp [nonzero, W, test, and_comm]
  rw [eq, card_erase_add_one z, ← size, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma bound {K : Type*} [Field K] [Fintype K] [DecidableEq K] (f : V K)
    (hf : f ∈ nonzero K) : (zeros f).card ≤ 3 := by
  by_contra! h
  obtain ⟨s, sub, hs⟩ := Finset.exists_subset_card_eq (show 4 ≤ (zeros f).card by omega)
  have a := nullCount s (by omega); rw [hs, Nat.sub_self, pow_zero] at a
  have b : 0 < ((nonzero K).filter fun t => s ⊆ zeros t).card :=
    card_pos.mpr ⟨f, mem_filter.mpr ⟨hf, sub⟩⟩
  omega

private def layer {K : Type*} [Field K] [Fintype K] [DecidableEq K] (j : ℕ) :
    Finset (V K) :=
  (nonzero K).filter fun f => (zeros f).card = j

private lemma moment {K : Type*} [Field K] [Fintype K] [DecidableEq K] (r : Fin 4) :
    (∑ j : Fin 4, (layer (K := K) j.val).card * j.val.choose r.val) =
      (Fintype.card K + 1).choose r.val * (Fintype.card K ^ (4 - r.val) - 1) := by
  classical
  let U := nonzero K; let T := ((univ : Finset (P K)).powersetCard r.val)
  let j (f : V K) : Fin 4 := ⟨min (zeros f).card 3, by omega⟩
  have jval (f : V K) (h : f ∈ U) : (j f).val = (zeros f).card := min_eq_left (bound f h)
  have subs (f : V K) : (T.filter fun s => s ⊆ zeros f) = (zeros f).powersetCard r.val :=
    by ext s; simp [T, Finset.mem_powersetCard, and_comm]
  have cnt (s : Finset (P K)) (hs : s ∈ T) :
    (U.filter fun f => s ⊆ zeros f).card = Fintype.card K ^ (4 - r.val) - 1 := by
    have e : s.card = r.val := (Finset.mem_powersetCard.mp hs).2
    have c := nullCount s (show s.card ≤ 4 by omega); rw [e] at c
    change ((nonzero K).filter fun f => s ⊆ zeros f).card = _; omega
  have inner (i : Fin 4) : (U.filter fun f => j f = i) = layer i.val := by
    apply filter_congr; intro f hf; rw [Fin.ext_iff, jval f hf]
  calc
    _ = ∑ i : Fin 4, ∑ f ∈ U.filter (fun f => j f = i), (j f).val.choose r.val := by
      apply sum_congr rfl; intro i _
      rw [sum_congr rfl
          (fun _ hf =>
            congrArg (fun u : Fin 4 => u.val.choose r.val) (mem_filter.mp hf).2),
        sum_const, smul_eq_mul, inner]
    _ = ∑ f ∈ U, (j f).val.choose r.val := by rw [sum_fiberwise_eq_sum_filter]; simp
    _ = ∑ f ∈ U, ∑ s ∈ T, if s ⊆ zeros f then 1 else 0 := by
      apply sum_congr rfl
      intro f hf; rw [jval f hf, ← Finset.card_powersetCard, ← subs, Finset.card_filter]
    _ = ∑ s ∈ T, (U.filter fun f => s ⊆ zeros f).card := by
      rw [sum_comm]
      simp only [Finset.card_filter]
    _ = _ := by
      rw [sum_congr rfl cnt, sum_const, smul_eq_mul]
      simp [T, Fintype.card_option]

private lemma moments {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    let q : ℤ := Fintype.card K
    let n (i : ℕ) : ℤ := (layer (K := K) i).card
    6 * n 3 = q * (q + 1) * (q - 1) ^ 2 ∧
      n 2 = q * (q + 1) * (q - 1) ∧
        2 * (n 1 - (q ^ 2 - 1)) = q * (q + 1) * (q - 1) ^ 2 ∧
          3 * n 0 = q * (q + 1) * (q - 1) ^ 2 := by
  intro q n; have pos : 0 < Fintype.card K := Fintype.card_pos
  have eq (i : Fin 4) :
    (∑ j : Fin 4, (layer (K := K) j.val).card * j.val.choose i.val) +
        (Fintype.card K + 1).choose i.val =
      (Fintype.card K + 1).choose i.val * Fintype.card K ^ (4 - i.val) := by
    rw [moment, ← Nat.mul_succ]; congr 1
    exact Nat.sub_add_cancel (Nat.one_le_pow _ _ pos)
  let B (i : ℕ) : ℤ := (Fintype.card K + 1).choose i
  have ints (i : Fin 4) :
    (∑ j : Fin 4, n j.val * (j.val.choose i.val : ℤ)) + B i.val =
      B i.val * q ^ (4 - i.val) :=
    by dsimp [B, n, q]; exact_mod_cast eq i
  have e0 := ints 0; have e1 := ints 1; have e2 := ints 2; have e3 := ints 3
  simp only [Fin.sum_univ_four] at e0 e1 e2 e3
  change n 0 * 1 + n 1 * 1 + n 2 * 1 + n 3 * 1 + B 0 = B 0 * q ^ 4 at e0
  change n 0 * 0 + n 1 * 1 + n 2 * 2 + n 3 * 3 + B 1 = B 1 * q ^ 3 at e1
  change n 0 * 0 + n 1 * 0 + n 2 * 1 + n 3 * 3 + B 2 = B 2 * q ^ 2 at e2
  change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 1 + B 3 = B 3 * q ^ 1 at e3
  have z0 : B 0 = 1 := by simp [B]
  have z1 : B 1 = q + 1 := by simp [B, q]
  have h2 : 2 * B 2 = q * (q + 1) := by
    have e := Nat.choose_succ_right_eq (Fintype.card K + 1) 1
    rw [Nat.choose_one_right, Nat.add_sub_cancel] at e; dsimp [B, q]
    exact_mod_cast
      (by nlinarith only [e] :
        2 * (Fintype.card K + 1).choose 2 = Fintype.card K * (Fintype.card K + 1))
  have h3 : 3 * B 3 = (q - 1) * B 2 := by
    have e := Nat.choose_succ_right_eq (Fintype.card K + 1) 2
    rw [show Fintype.card K + 1 - 2 = Fintype.card K - 1 by
    omega] at e; zify [pos] at e
    dsimp [B, q]; linear_combination e
  rw [z0] at e0; rw [z1] at e1
  have a3 : 6 * n 3 = q * (q + 1) * (q - 1) ^ 2 := by
    linear_combination 6 * e3 + 2 * (q - 1) * h3 + (q - 1) ^ 2 * h2
  have a2 : n 2 = q * (q + 1) * (q - 1) := by
    linear_combination e2 - 3 * e3 - (q - 1) * h3 + (q - 1) * h2
  have a1 : 2 * (n 1 - (q ^ 2 - 1)) = q * (q + 1) * (q - 1) ^ 2 := by
    linear_combination 2 * e1 - 4 * a2 - a3
  exact ⟨a3, a2, a1, by nlinarith only [e0, a1, a2, a3]⟩

private def cube {K : Type*} [Field K] (v : P K) (k : K) : V K :=
  k • prod3 (lin v) (lin v) (lin v)

private lemma evCube {K : Type*} [Field K] (k : K) (v w : P K) :
    ev (cube v k) w = k * (atL (lin v) w) ^ 3 := by
  change ev (k • prod3 (lin v) (lin v) (lin v)) w = _
  have eq :=
    congrFun ((lm { w }).map_smul k (prod3 (lin v) (lin v) (lin v)))
      (⟨w, mem_singleton_self _⟩)
  change ev _ w = k * ev _ w at eq; rw [eq, evProd]; ring

private def trip (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset (V K) :=
  ((univ.erase (0 : K)) ×ˢ (univ : Finset (P K))).image fun p => cube p.2 p.1

private lemma triplePart {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    trip K ⊆ layer 1 ∧ (trip K).card = (Fintype.card K - 1) * (Fintype.card K + 1) := by
  have rt (k : K) (h : k ≠ 0) (p : P K) : zeros (cube p k) = { p } := by
    ext v
    simp only [zeros, mem_filter, mem_univ, true_and, evCube, mul_eq_zero, h, false_or,
      pow_eq_zero_iff (by decide : 3 ≠ 0), van, mem_singleton]
    exact eq_comm
  have nz (k : K) (h : k ≠ 0) (p : P K) : cube p k ≠ 0 := by
    intro z; have e := rt k h p; rw [z] at e
    have full : zeros (0 : V K) = univ := by ext v; simp [zeros, ev]
    rw [full] at e; have c := congrArg Finset.card e; simp [Fintype.card_option] at c
  constructor
  · intro f hf; obtain ⟨⟨k, p⟩, hp, rfl⟩ := mem_image.mp hf
    obtain ⟨hk, _⟩ := mem_product.mp hp; have n := (mem_erase.mp hk).1
    exact
      mem_filter.mpr
        ⟨mem_erase.mpr ⟨nz k n p, mem_univ _⟩, by rw [rt k n p, card_singleton]⟩
  · rw [trip, card_image_of_injOn, card_product, card_erase_of_mem (mem_univ (0 : K)),
      card_univ, card_univ, Fintype.card_option]
    rintro ⟨k, p⟩ hk ⟨l, q⟩ hl e; have kp := (mem_erase.mp (mem_product.mp hk).1).1
    have lq := (mem_erase.mp (mem_product.mp hl).1).1; have z := congrArg zeros e
    rw [rt k kp p, rt l lq q, singleton_inj] at z; subst q; refine Prod.ext ?_ rfl
    cases p with
    | none => exact (by simpa [cube, lin, prod3] using congrFun e 3)
    | some x => exact (by simpa [cube, lin, prod3] using congrFun e 0)

private lemma fiber {K : Type*} [Field K] [Fintype K] [DecidableEq K] (u : P K) (z : K) :
    ((univ : Finset (V K)).filter fun f => ev f u = z).card = Fintype.card K ^ 3 := by
  classical
  let s : Finset (P K) := { u }; let L := lm s; have sur := onto s (by simp [s])
  obtain ⟨a, ha⟩ := sur (fun _ => z)
  have f (v : V K) : (∀ x : ↥s, L v x = z) ↔ ev v u = z := by
    constructor
    · intro h; exact h ⟨u, mem_singleton_self _⟩
    · intro h ⟨x, hx⟩; obtain rfl : x = u := mem_singleton.mp hx; exact h
  have aa : ev a u = z := (f a).mp (fun x => congrFun ha x)
  let e : { v : V K // ev v u = z } ≃ L.ker :=
    {
      toFun := fun v =>
        ⟨v.val - a, by
          rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; funext x
          exact ((f _).mpr v.property x).trans (((f _).mpr aa x).symm)⟩,
      invFun := fun x =>
        ⟨x.val + a,
          (f _).mp
            (fun w => by
              have h := congrFun (LinearMap.mem_ker.mp x.property) w
              change L (x.val + a) w = z
              rw [map_add, Pi.add_apply, h, Pi.zero_apply, zero_add]
              exact (f _).mpr aa w)⟩,
      left_inv := fun v => Subtype.ext (sub_add_cancel ..),
      right_inv := fun x => Subtype.ext (add_sub_cancel_right ..) }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card]
  congr 1; have h := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr (onto s (by simp [s])), finrank_top, Module.finrank_pi,
    Module.finrank_pi, Fintype.card_coe, Fintype.card_fin,
    show s.card = 1 by
  simp [s]] at h
  omega

private def groups (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Fin 5 → Finset (V K) :=
  ![layer 3, (layer 1) \ (trip K), layer 0, layer 2, trip K]

private def accept {K : Type*} [Field K] [Fintype K] [DecidableEq K] (i : Fin 5)
    (r : V K → P K) (z : V K → K) : Finset (V K × V K) :=
  (((groups K i) ×ˢ (univ : Finset (V K))).filter fun g =>
    i.val < 3 ∨ ev g.2 (r g.1) ≠ z g.1)

private lemma numAccept {K : Type*} [Field K] [Fintype K] [DecidableEq K] (i : Fin 5)
    (r : V K → P K) (z : V K → K) :
    (accept i r z).card =
      (groups K i).card *
        (if i.val < 3 then Fintype.card K ^ 4
        else Fintype.card K ^ 4 - Fintype.card K ^ 3) := by
  classical
  let S := accept i r z
  have h : Set.MapsTo (fun x : V K × V K => x.1) (↑S) (↑(groups K i)) := by
    intro x hx
    change x ∈ accept i r z at hx; exact (mem_product.mp (mem_filter.mp hx).1).1
  rw [show (accept i r z).card = S.card from rfl, card_eq_sum_card_fiberwise h]
  let q := Fintype.card K
  have c : Fintype.card (V K) = q ^ 4 := by simp [V, Fintype.card_pi, q]
  have inner (f : V K) (hf : f ∈ groups K i) :
    (S.filter fun x => x.1 = f).card = if i.val < 3 then q ^ 4 else q ^ 4 - q ^ 3 := by
    let T : Finset (V K) := univ.filter fun w => i.val < 3 ∨ ev w (r f) ≠ z f
    have eq : S.filter (fun x => x.1 = f) = ({ f } : Finset (V K)) ×ˢ T := by
      ext ⟨v, w⟩
      simp only [S, accept, T, mem_filter, mem_product, mem_singleton, mem_univ, and_true,
        true_and]
      constructor <;> rintro h <;> aesop
    rw [eq, card_product, card_singleton, one_mul]; by_cases small : i.val < 3
    · simp [T, small, c]
    · simp only [T, small, false_or, ite_false]; have cf := fiber (r f) (z f)
      have sum :=
        Finset.card_filter_add_card_filter_not (s := (univ : Finset (V K)))
          (fun w => ev w (r f) = z f)
      rw [card_univ, c, cf] at sum
      exact Nat.eq_sub_of_add_eq (by rw [Nat.add_comm]; exact sum)
  rw [sum_congr rfl inner, sum_const, smul_eq_mul]

private lemma ratios {K : Type*} [Field K] [Fintype K] [DecidableEq K] (r : V K → P K)
    (z : V K → K) :
    let q : ℤ := Fintype.card K
    let A := q ^ 3 * (q - 1) ^ 2 * (q + 1)
    let N (i : Fin 5) : ℤ := (accept i r z).card
    6 * N 0 = A * q ^ 2 ∧
      2 * N 1 = A * q ^ 2 ∧ 3 * N 2 = A * q ^ 2 ∧ N 3 = A * q ∧ N 4 = A := by
  intro q a n; obtain ⟨h3, h2, h1, h0⟩ := moments (K := K)
  obtain ⟨ts, ct⟩ := triplePart (K := K); have le := card_le_card ts
  have pos := Fintype.card_pos (α := K)
  have pw : Fintype.card K ^ 3 ≤ Fintype.card K ^ 4 :=
    Nat.pow_le_pow_right pos (by decide)
  dsimp only [n, a, q]
  simp only [numAccept, groups, Matrix.cons_val_zero, Matrix.cons_val_one,
    card_sdiff_of_subset ts]
  norm_num [Fin.isValue]; push_cast [le, pw] at *
  have tr : ((trip K).card : ℤ) = (Fintype.card K : ℤ) ^ 2 - 1 := by
    rw [ct]
    push_cast [pos]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (Fintype.card K : ℤ) ^ 4 * h3
  · rw [tr]; linear_combination (Fintype.card K : ℤ) ^ 4 * h1
  · linear_combination (Fintype.card K : ℤ) ^ 4 * h0
  · linear_combination (((Fintype.card K : ℤ) ^ 4) - (Fintype.card K : ℤ) ^ 3) * h2
  · rw [tr]; ring

private def F (a b c d x y : ℤ) : ℤ :=
  a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3

private lemma carry (p a b c d A B C D x y k : ℤ) (pn : p ≠ 0)
    (h : F a b c d x y = p * k) :
    p ^ 2 ∣ F (a + p * A) (b + p * B) (c + p * C) (d + p * D) x y ↔
      p ∣ k + F A B C D x y := by
  have e :
    F (a + p * A) (b + p * B) (c + p * C) (d + p * D) x y = p * (k + F A B C D x y) := by
    unfold F at *; linear_combination h
  rw [e, pow_two]; exact mul_dvd_mul_iff_left pn

private lemma pointLift (p a b c d x y i j : ℤ)
    (hx : p ∣ 3 * a * x ^ 2 + 2 * b * x * y + c * y ^ 2)
    (hy : p ∣ b * x ^ 2 + 2 * c * x * y + 3 * d * y ^ 2) :
    F a b c d (x + p * i) (y + p * j) ≡ F a b c d x y [ZMOD p ^ 2] := by
  obtain ⟨v, hv⟩ := hx; obtain ⟨w, hw⟩ := hy; apply Int.modEq_iff_dvd.mpr
  refine
    ⟨-(i * v + j * w + i ^ 2 * (3 * a * x + b * y) + i * j * (2 * b * x + 2 * c * y) +
            j ^ 2 * (c * x + 3 * d * y) +
          p * F a b c d i j),
      ?_⟩
  unfold F; linear_combination -p * i * hv - p * j * hw

private lemma total {K : Type*} [Field K] [Fintype K] [DecidableEq K] (r : V K → P K)
    (z : V K → K) :
    (∑ i : Fin 5, ((accept i r z).card : ℤ)) =
      (Fintype.card K : ℤ) ^ 3 * ((Fintype.card K : ℤ) ^ 2 - 1) *
        ((Fintype.card K : ℤ) ^ 3 - 1) := by
  obtain ⟨a, b, c, d, e⟩ := ratios r z; rw [Fin.sum_univ_five]
  nlinarith only [a, b, c, d, e]

private lemma sample2 (r : V (ZMod 2) → P (ZMod 2)) (z : V (ZMod 2) → ZMod 2) :
    ∀ i : Fin 5, (accept i r z).card = ![16, 48, 32, 48, 24] i := by
  obtain ⟨a, b, c, d, e⟩ := ratios r z; norm_num [ZMod.card] at a b c d e; intro i
  fin_cases i <;> dsimp <;> omega

private lemma sample3 (r : V (ZMod 3) → P (ZMod 3)) (z : V (ZMod 3) → ZMod 3) :
    ∀ i : Fin 5, (accept i r z).card = ![648, 1944, 1296, 1296, 432] i := by
  obtain ⟨a, b, c, d, e⟩ := ratios r z; norm_num [ZMod.card] at a b c d e; intro i
  fin_cases i <;> dsimp <;> omega

/-- **Maximal binary cubic residues by splitting and ramification.**
Write $f=ax^3+bx^2y+cxy^2+dy^3$. For each prime $p$, count coefficients
modulo $p^2$, not isomorphism classes. Use the local maximality criterion
for a nonsingular integral cubic: reject a zero reduction; at a repeated
projective root $P$ reject exactly the lifts with $f(P)=0\pmod {p^2}$.
The two first derivatives vanish modulo $p$ there, so changing the primitive
lift of $P$ does not change whether the value vanishes. In the charts
$(x:1)$ and $(1:0)$ one coefficient has multiplier one. Exactly $p^3$ of
the $p^4$ lifts fail at a repeated root, regardless of the carry from the
lower coefficients.

Put $A=p^3(p-1)^2(p+1)$. In the order three simple rational factors, one
rational and one irreducible quadratic factor, an irreducible cubic, a
double and a single rational factor, and a triple rational factor, the
accepted counts are $Ap^2/6,Ap^2/2,Ap^2/3,Ap,A$. Their sum is
$p^3(p^2-1)(p^3-1)$. The residue computation uses the projective root
counts, distinguishing scalar cubes of linear forms among forms with one
rational root. At two the five numbers are $16,48,32,48,24$; at three
they are $648,1944,1296,1296,432$. By the Chinese remainder theorem,
partial ramification at two and inertness at three occur
in $62208$ of the $36^4$ classes. The fraction is $1/27$, or $6/91$
conditional on maximality at both primes. No limiting density is asserted.

Source: M. M. Wood, [Asymptotics for number fields and class groups](https://swc-math.github.io/aws/2014/2014WoodNotes.pdf#page=32),
§§11.1, 11.8 and 12.1, pp. 32–33, 42 and 44. The parametrization and
local sieve come from the notes. The finite counts are derived here. -/
public theorem maximal_binary_cubic_residues_by_ramification_and_splitting :
    let F (a b c d x y : ℤ) := a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3
    (∀ p a b c d A B C D x y k : ℤ,
        p ≠ 0 →
          F a b c d x y = p * k →
            (p ^ 2 ∣ F (a + p * A) (b + p * B) (c + p * C) (d + p * D) x y ↔
              p ∣ k + F A B C D x y)) ∧
      (∀ p a b c d x y i j : ℤ,
          p ∣ 3 * a * x ^ 2 + 2 * b * x * y + c * y ^ 2 →
            p ∣ b * x ^ 2 + 2 * c * x * y + 3 * d * y ^ 2 →
              F a b c d (x + p * i) (y + p * j) ≡ F a b c d x y [ZMOD p ^ 2]) ∧
        (let counts (K : Type) [Field K] [Fintype K] [DecidableEq K]
          (root : (Fin 4 → K) → Option K) (carry : (Fin 4 → K) → K) (i : Fin 5) : ℕ :=
          let xy : Option K → K × K := fun u =>
            match u with
            | none => (1, 0)
            | some x => (x, 1)
          let ev (f : Fin 4 → K) (u : Option K) : K :=
            let (x, y) := xy u
            f 0 * x ^ 3 + f 1 * x ^ 2 * y + f 2 * x * y ^ 2 + f 3 * y ^ 3
          let L (j : ℕ) :=
            (univ.erase (0 : Fin 4 → K)).filter fun f =>
              ((univ : Finset (Option K)).filter fun u => ev f u = 0).card = j
          let pure (c : K) (u : Option K) : Fin 4 → K :=
            let l : K × K :=
              match u with
              | none => (0, 1)
              | some x => (1, -x)
            c •
              ![l.1 * l.1 * l.1, l.1 * l.1 * l.2 + l.1 * l.2 * l.1 + l.2 * l.1 * l.1,
                l.1 * l.2 * l.2 + l.2 * l.1 * l.2 + l.2 * l.2 * l.1, l.2 * l.2 * l.2]
          let cubes :=
            ((univ.erase (0 : K)) ×ˢ (univ : Finset (Option K))).image fun v =>
              pure v.1 v.2
          let T := ![L 3, L 1 \ cubes, L 0, L 2, cubes] i
          ((T ×ˢ univ).filter fun x => i.val < 3 ∨ ev x.2 (root x.1) ≠ carry x.1).card
        (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (r : (Fin 4 → K) → Option K)
            (z : (Fin 4 → K) → K),
            let q : ℤ := Fintype.card K
            let A := q ^ 3 * (q - 1) ^ 2 * (q + 1)
            let N (i : Fin 5) : ℤ := counts K r z i
            (6 * N 0 = A * q ^ 2 ∧
                2 * N 1 = A * q ^ 2 ∧ 3 * N 2 = A * q ^ 2 ∧ N 3 = A * q ∧ N 4 = A) ∧
              ∑ i : Fin 5, N i = q ^ 3 * (q ^ 2 - 1) * (q ^ 3 - 1)) ∧
          ∀ (r : (Fin 4 → ZMod 2) → Option (ZMod 2)) (z : (Fin 4 → ZMod 2) → ZMod 2)
            (s : (Fin 4 → ZMod 3) → Option (ZMod 3)) (w : (Fin 4 → ZMod 3) → ZMod 3),
            let M := counts (ZMod 2) r z
            let N := counts (ZMod 3) s w
            (∀ i : Fin 5, M i = ![16, 48, 32, 48, 24] i) ∧
              (∀ i : Fin 5, N i = ![648, 1944, 1296, 1296, 432] i) ∧
                M 3 * N 2 = 62208 ∧
                  27 * (M 3 * N 2) = 36 ^ 4 ∧
                    91 * (M 3 * N 2) = 6 * (∑ i : Fin 5, M i) * (∑ i : Fin 5, N i)) := by
  intro F; refine ⟨carry, pointLift, ?_⟩; intro counts
  have eq (K : Type) [Field K] [Fintype K] [DecidableEq K] (r : V K → P K) (z : V K → K)
    (i : Fin 5) : counts K r z i = (accept i r z).card := by rfl
  constructor
  · intro K _ _ _ r z q A N; dsimp only [N]; simp only [eq]; exact ⟨ratios r z, total r z⟩
  · intro r z s w M N; dsimp only [M, N]; simp only [eq]; have a := sample2 r z
    have b := sample3 s w; refine ⟨a, b, ?_⟩; simp_rw [a, b]; decide +kernel


end BinaryCubicSieve
