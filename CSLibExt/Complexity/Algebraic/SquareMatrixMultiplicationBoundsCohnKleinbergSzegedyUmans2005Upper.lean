/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBounds
public import CSLibExt.Complexity.Algebraic.StrassenCircuit
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import all CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsRectangularOperationRankBridge
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# The Cohn–Kleinberg–Szegedy–Umans bound on the square exponent

The theorem `cohnKleinbergSzegedyUmans2005Upper` bounds the square matrix multiplication
circuit exponent over every field by $2.41$. The proof extracts independent products from powers
of the small Coppersmith–Winograd tensor using progression-free sets, then applies the
equal-size case of the asymptotic sum inequality.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

open Cslib.Complexity.Algebraic MatrixMultiplicationExponent

universe u

private theorem rank_of_family {R A B C I : Type*} [Semiring R] [Fintype I]
    {T : A → B → C → R} (t : I → RankOneTrilinearTerm R A B C)
    (h : ∀ a b c, T a b c = ∑ i, (t i).eval a b c) :
    HasTrilinearRankAtMost T (Fintype.card I) := by
  classical
  let e := Fintype.equivFin I
  refine ⟨List.ofFn (t ∘ e.symm), by simp, fun a b c => ?_⟩
  rw [h, List.map_ofFn, List.sum_ofFn]
  exact (e.symm.sum_comp fun i => (t i).eval a b c).symm

private theorem rank_restrict {R A B C A' B' C' : Type*} [Semiring R]
    {T : A → B → C → R} {r : ℕ} (h : HasTrilinearRankAtMost T r)
    (f : A' → A) (g : B' → B) (k : C' → C) :
    HasTrilinearRankAtMost (fun a b c => T (f a) (g b) (k c)) r := by
  obtain ⟨t, ht, he⟩ := h
  let restrict (s : RankOneTrilinearTerm R A B C) :
      RankOneTrilinearTerm R A' B' C' :=
    ⟨s.left ∘ f, s.middle ∘ g, s.right ∘ k⟩
  refine ⟨t.map restrict, by simpa using ht, fun a b c => ?_⟩
  simpa only [List.map_map, Function.comp_def, RankOneTrilinearTerm.eval, restrict] using
    he (f a) (g b) (k c)

private theorem rank_pow {R A B C : Type*} [CommSemiring R]
    {T : A → B → C → R} {r : ℕ} (h : HasTrilinearRankAtMost T r) (n : ℕ) :
    HasTrilinearRankAtMost
      (fun (a : Fin n → A) (b : Fin n → B) (c : Fin n → C) => ∏ j, T (a j) (b j) (c j))
      (r ^ n) := by
  classical
  obtain ⟨t, ht, he⟩ := h
  let s (i : Fin n → Fin t.length) :
      RankOneTrilinearTerm R (Fin n → A) (Fin n → B) (Fin n → C) :=
    ⟨fun a => ∏ j, (t.get (i j)).left (a j),
      fun b => ∏ j, (t.get (i j)).middle (b j),
      fun c => ∏ j, (t.get (i j)).right (c j)⟩
  refine (rank_of_family s ?_).mono ?_
  · intro a b c
    have hsum (j : Fin n) : T (a j) (b j) (c j) =
        ∑ i : Fin t.length, (t.get i).eval (a j) (b j) (c j) := by
      rw [he]
      conv_lhs => rw [← List.ofFn_get t]
      simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    simp_rw [hsum]
    rw [Finset.prod_univ_sum]
    simp only [RankOneTrilinearTerm.eval, s, Finset.prod_mul_distrib, Fintype.piFinset_univ]
  · simpa using Nat.pow_le_pow_left ht n

private theorem rank_coeff {F A B C : Type*} [Field F]
    {P : A → B → C → Polynomial F} {r : ℕ}
    (h : HasTrilinearRankAtMost P r) (d : ℕ) :
    HasTrilinearRankAtMost (fun a b c => (P a b c).coeff d) (r * (d + 1) ^ 2) := by
  classical
  obtain ⟨t, ht, he⟩ := h
  let s (i : Fin t.length × Fin (d + 1) × Fin (d + 1)) :
      RankOneTrilinearTerm F A B C :=
    ⟨fun a => if (i.2.2 : ℕ) ≤ (i.2.1 : ℕ)
      then ((t.get i.1).left a).coeff i.2.2 else 0,
      fun b => ((t.get i.1).middle b).coeff ((i.2.1 : ℕ) - (i.2.2 : ℕ)),
      fun c => ((t.get i.1).right c).coeff (d - (i.2.1 : ℕ))⟩
  refine (rank_of_family s ?_).mono ?_
  · intro a b c
    have hsum : P a b c = ∑ i : Fin t.length, (t.get i).eval a b c := by
      rw [he]
      conv_lhs => rw [← List.ofFn_get t]
      simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    rw [hsum, Polynomial.finsetSum_coeff, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [RankOneTrilinearTerm.eval, Polynomial.coeff_mul, Fintype.sum_prod_type, s]
    let A := (t.get i).left a
    let B := (t.get i).middle b
    let C := (t.get i).right c
    let f (j k : ℕ) := A.coeff k * B.coeff (j - k) * C.coeff (d - j)
    let g (j : ℕ) := ∑ k ∈ Finset.range (j + 1), f j k
    change (∑ x ∈ Finset.antidiagonal d,
      (∑ y ∈ Finset.antidiagonal x.1, A.coeff y.1 * B.coeff y.2) * C.coeff x.2) = _
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
    change (∑ j ∈ Finset.range (d + 1), g j) = _
    rw [← Fin.sum_univ_eq_sum_range g]
    apply Finset.sum_congr rfl
    intro j _
    let g' (k : ℕ) := if k ≤ (j : ℕ) then f j k else 0
    have hg' : (∑ k : Fin (d + 1), g' k) = ∑ k ∈ Finset.range (d + 1), g' k :=
      Fin.sum_univ_eq_sum_range g' (d + 1)
    have hform : (∑ k : Fin (d + 1),
        (if (k : ℕ) ≤ (j : ℕ) then A.coeff k else 0) * B.coeff (j - (k : ℕ)) *
          C.coeff (d - (j : ℕ))) = ∑ k : Fin (d + 1), g' k := by
      simp only [g', f, ite_mul, zero_mul]
    change g j = _
    rw [hform, hg']
    unfold g
    symm
    have hj : (j : ℕ) + 1 ≤ d + 1 := Nat.succ_le_of_lt j.isLt
    apply Eq.trans (Finset.sum_subset (Finset.range_mono hj) ?_).symm
    · apply Finset.sum_congr rfl
      intro k hk
      simp [g', Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
    · intro k _ hk
      have hkj : ¬ k ≤ (j : ℕ) := by simpa using hk
      simp [g', hkj]
  · simp only [Fintype.card_prod, Fintype.card_fin, pow_two]
    exact Nat.mul_le_mul_right _ ht


open Polynomial

/-- Each nonzero entry has one zero coordinate and two equal nonzero coordinates. -/
private def smallTensor (F : Type u) [Field F] (q : ℕ) :
    Option (Fin q) → Option (Fin q) → Option (Fin q) → F
  | none, some b, some c => if b = c then 1 else 0
  | some a, none, some c => if a = c then 1 else 0
  | some a, some b, none => if a = b then 1 else 0
  | _, _, _ => 0

private noncomputable def elementaryFactor {F : Type u} [Field F] {q : ℕ} (i : Fin q) :
    Option (Fin q) → F[X]
  | none => 1
  | some a => if a = i then X else 0

private noncomputable def correctionFactor {F : Type u} [Field F] {q : ℕ} : Option (Fin q) → F[X]
  | none => 1
  | some _ => X ^ 2

private noncomputable def zeroFactor {F : Type u} [Field F] {q : ℕ} : Option (Fin q) → F[X]
  | none => 1
  | some _ => 0

private noncomputable def deformation (F : Type u) [Field F] (q : ℕ)
    (a b c : Option (Fin q)) : F[X] :=
  (∑ i, X * elementaryFactor i a * elementaryFactor i b * elementaryFactor i c) -
    correctionFactor a * correctionFactor b * correctionFactor c +
    (1 - (q : F[X]) * X) * zeroFactor a * zeroFactor b * zeroFactor c

private theorem deformation_rank (F : Type u) [Field F] (q : ℕ) :
    HasTrilinearRankAtMost (deformation F q) (q + 2) := by
  classical
  let term : Fin q ⊕ Fin 2 →
      RankOneTrilinearTerm F[X] (Option (Fin q)) (Option (Fin q)) (Option (Fin q))
    | .inl i => ⟨fun a => X * elementaryFactor i a, elementaryFactor i, elementaryFactor i⟩
    | .inr i => if i = 0 then ⟨fun a => -correctionFactor a, correctionFactor, correctionFactor⟩
      else ⟨fun a => (1 - (q : F[X]) * X) * zeroFactor a, zeroFactor, zeroFactor⟩
  refine (rank_of_family term ?_).mono (by simp)
  intro a b c
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [term, RankOneTrilinearTerm.eval, deformation, sub_eq_add_neg, add_assoc]

private theorem deformation_leading (F : Type u) [Field F] (q : ℕ) (a b c : Option (Fin q)) :
    ∃ p : F[X], deformation F q a b c = X ^ 3 * (C (smallTensor F q a b c) + X * p) := by
  classical
  cases a <;> cases b <;> cases c
  · refine ⟨0, ?_⟩
    simp [deformation, elementaryFactor, correctionFactor, zeroFactor, smallTensor]
  · refine ⟨0, ?_⟩
    simp [deformation, elementaryFactor, correctionFactor, zeroFactor, smallTensor, mul_ite,
      pow_two]
  · refine ⟨0, ?_⟩
    simp [deformation, elementaryFactor, correctionFactor, zeroFactor, smallTensor, mul_ite,
      pow_two]
  · rename_i b c
    refine ⟨-1, ?_⟩
    by_cases h : c = b <;>
      simp [deformation, elementaryFactor, correctionFactor, zeroFactor, smallTensor,
        mul_ite, ite_mul, h, eq_comm (a := b) (b := c)] <;> ring
  · refine ⟨0, ?_⟩
    simp [deformation, elementaryFactor, correctionFactor, zeroFactor, smallTensor, mul_ite,
      pow_two]
  · rename_i a c
    refine ⟨-1, ?_⟩
    by_cases h : c = a <;>
      simp [deformation, elementaryFactor, correctionFactor, zeroFactor, smallTensor,
        mul_ite, ite_mul, h, eq_comm (a := a) (b := c)] <;> ring
  · rename_i a b
    refine ⟨-1, ?_⟩
    by_cases h : b = a <;>
      simp [deformation, elementaryFactor, correctionFactor, zeroFactor, smallTensor,
        mul_ite, ite_mul, h, eq_comm (a := a) (b := b)] <;> ring
  · rename_i a b c
    refine ⟨(if b = a ∧ c = a then 1 else 0) - X ^ 2, ?_⟩
    by_cases hb : b = a <;> by_cases hc : c = a <;>
      simp [deformation, elementaryFactor, correctionFactor, zeroFactor, smallTensor,
        mul_ite, ite_mul, hb, hc, eq_comm (a := a) (b := c)] <;> ring

private theorem smallTensor_power_rank (F : Type u) [Field F] (q n : ℕ) :
    HasTrilinearRankAtMost (fun (a b c : Fin n → Option (Fin q)) =>
      ∏ j, smallTensor F q (a j) (b j) (c j)) ((q + 2) ^ n * (3 * n + 1) ^ 2) := by
  classical
  convert rank_coeff (rank_pow (deformation_rank F q) n) (3 * n) using 1
  ext a b c
  choose p hp using fun j : Fin n => deformation_leading F q (a j) (b j) (c j)
  simp_rw [hp]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  simp only [Polynomial.coeff_X_pow_mul', le_refl, ↓reduceIte, Nat.sub_self,
    ← Polynomial.constantCoeff_apply, map_prod, map_add, map_mul]
  simp [Polynomial.constantCoeff_apply]


/-- The square multiplication tensor with an arbitrary indexing type. -/
private def squareTensor (F : Type u) [Field F] (J : Type*) [DecidableEq J] :
    (J × J) → (J × J) → (J × J) → F :=
  fun a b c => if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then 1 else 0

/-- Independent square matrix products with a common indexing type. -/
private def batchTensor (F : Type u) [Field F] (I J : Type*) [DecidableEq I] [DecidableEq J] :
    (I × (J × J)) → (I × (J × J)) → (I × (J × J)) → F :=
  fun a b c => if a.1 = b.1 ∧ b.1 = c.1 then squareTensor F J a.2 b.2 c.2 else 0

private theorem square_rank_reindex {F J K : Type*} [Field F] [DecidableEq J] [DecidableEq K]
    {r : ℕ} (h : HasTrilinearRankAtMost (squareTensor F J) r) (e : K ↪ J) :
    HasTrilinearRankAtMost (squareTensor F K) r := by
  have h' := rank_restrict h (fun a : K × K => (e a.1, e a.2))
    (fun b : K × K => (e b.1, e b.2)) (fun c : K × K => (e c.1, e c.2))
  convert h' using 1
  ext a b c
  simp only [squareTensor, e.injective.eq_iff]

private theorem batch_rank_power {F I J : Type*} [Field F] [DecidableEq I] [DecidableEq J]
    {r : ℕ} (h : HasTrilinearRankAtMost (batchTensor F I J) r) (n : ℕ) :
    HasTrilinearRankAtMost (batchTensor F (Fin n → I) (Fin n → J)) (r ^ n) := by
  classical
  let reindex (a : (Fin n → I) × ((Fin n → J) × (Fin n → J))) :
      Fin n → I × (J × J) := fun j => (a.1 j, a.2.1 j, a.2.2 j)
  convert rank_restrict (rank_pow h n) reindex reindex reindex using 1
  ext a b c
  simp only [batchTensor, squareTensor, reindex, ← ite_and, Fintype.prod_boole, forall_and,
    ← funext_iff]

private theorem batch_rank_comp {F I J K : Type*} [Field F] [Fintype I]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] {r s : ℕ}
    (h : HasTrilinearRankAtMost (squareTensor F J) r)
    (g : HasTrilinearRankAtMost (batchTensor F I K) s) (hI : r ≤ Fintype.card I) :
    HasTrilinearRankAtMost (squareTensor F (J × K)) s := by
  classical
  obtain ⟨t, ht, he⟩ := h
  let e : Fin t.length ↪ I :=
    (Fin.castLEEmb (ht.trans hI)).trans (Fintype.equivFin I).symm.toEmbedding
  obtain ⟨v, hv, hf⟩ := rank_restrict g
    (fun a : Fin t.length × (K × K) => (e a.1, a.2))
    (fun b : Fin t.length × (K × K) => (e b.1, b.2))
    (fun c : Fin t.length × (K × K) => (e c.1, c.2))
  let inner (a : (J × K) × (J × K)) : J × J := (a.1.1, a.2.1)
  let outer (a : (J × K) × (J × K)) : K × K := (a.1.2, a.2.2)
  let compose (w : RankOneTrilinearTerm F (Fin t.length × (K × K))
      (Fin t.length × (K × K)) (Fin t.length × (K × K))) :
      RankOneTrilinearTerm F ((J × K) × (J × K)) ((J × K) × (J × K)) ((J × K) × (J × K)) :=
    ⟨fun a => ∑ j, (t.get j).left (inner a) * w.left (j, outer a),
      fun b => ∑ j, (t.get j).middle (inner b) * w.middle (j, outer b),
      fun c => ∑ j, (t.get j).right (inner c) * w.right (j, outer c)⟩
  refine ⟨v.map compose, by simpa using hv, fun a b c => ?_⟩
  have hprod : squareTensor F (J × K) a b c =
      squareTensor F J (inner a) (inner b) (inner c) *
        squareTensor F K (outer a) (outer b) (outer c) := by
    simp only [squareTensor, Prod.ext_iff, inner, outer]
    split_ifs <;> simp_all
  rw [hprod, he]
  conv_lhs => rw [← List.ofFn_get t]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, List.map_map]
  conv_rhs => rw [← List.ofFn_get v]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  symm
  trans ∑ j : Fin t.length, ∑ k : Fin t.length, ∑ l : Fin t.length,
      (t.get l).left (inner a) * (t.get k).middle (inner b) * (t.get j).right (inner c) *
      (∑ i : Fin v.length, (v.get i).eval (l, outer a) (k, outer b) (j, outer c))
  · simp only [compose, RankOneTrilinearTerm.eval]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    ring
  · have hf' (j k l : Fin t.length) :
        (∑ i : Fin v.length, (v.get i).eval (j, outer a) (k, outer b) (l, outer c)) =
          if j = k ∧ k = l then squareTensor F K (outer a) (outer b) (outer c) else 0 := by
      have hh := hf (j, outer a) (k, outer b) (l, outer c)
      rw [← List.ofFn_get v, List.map_ofFn, List.sum_ofFn] at hh
      simpa only [batchTensor, e.injective.eq_iff, Function.comp_apply] using hh.symm
    simp_rw [hf', Finset.sum_mul, mul_ite, mul_zero]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [ite_and]
    simp [RankOneTrilinearTerm.eval]


private theorem square_rank_power {F J : Type*} [Field F] [DecidableEq J]
    {r : ℕ} (h : HasTrilinearRankAtMost (squareTensor F J) r) (n : ℕ) :
    HasTrilinearRankAtMost (squareTensor F (Fin n → J)) (r ^ n) := by
  classical
  let reindex (a : (Fin n → J) × (Fin n → J)) (j : Fin n) := (a.1 j, a.2 j)
  convert rank_restrict (rank_pow h n) reindex reindex reindex using 1
  ext a b c
  simp only [squareTensor, reindex, Fintype.prod_boole, forall_and, ← funext_iff]

private theorem square_rank_exponent_le_log {F : Type*} [Field F]
    {q r : ℕ} (hq : 1 < q) (hr : 0 < r)
    (h : HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F q) r) :
    matrixMultiplicationExponent F ≤ ENNReal.ofReal (Real.logb q r) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hw : 0 ≤ Real.logb (q : ℝ) (r : ℝ) :=
    Real.logb_nonneg hq' (by exact_mod_cast hr)
  apply matrixMultiplicationExponent_le_of_admissible
  refine ⟨hw, r, hr', 1, le_rfl, fun n hn => ?_⟩
  let k := Nat.log q n + 1
  have hsmall : n ≤ q ^ k := (Nat.lt_pow_succ_log_self hq n).le
  have hlarge : q ^ k ≤ q * n := by
    rw [show k = Nat.log q n + 1 from rfl, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self q (by omega))
  let e : Fin (q ^ k) ≃ (Fin k → Fin q) :=
    Fintype.equivOfCardEq (by simp)
  refine ⟨r ^ k, square_rank_reindex (square_rank_power h k)
    ((Fin.castLEEmb hsmall).trans e.toEmbedding), ?_⟩
  have hmul : (q : ℝ) ^ Real.logb (q : ℝ) (r : ℝ) = r :=
    Real.rpow_logb (by positivity) hq'.ne' hr'
  let w := Real.logb (q : ℝ) (r : ℝ)
  change ((r ^ k : ℕ) : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ w
  have hmul' : (q : ℝ) ^ w = (r : ℝ) := hmul
  rw [Nat.cast_pow, ← hmul', ← Real.rpow_mul_natCast (by positivity),
    mul_comm w (k : ℝ), Real.rpow_natCast_mul (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hw
  exact_mod_cast hlarge

open Filter Topology

/-- An equal-size instance of the asymptotic sum inequality. The tensor powers furnish batches of
block products for an outer algorithm with slightly fewer rank-one terms than batch slots. -/
private theorem rank_exponent_of_batch {F : Type*} [Field F]
    {I : Type*} [Fintype I] [DecidableEq I] {q r : ℕ}
    (hq : 1 < q) (hr : 0 < r) (hI : 1 < Fintype.card I)
    (h : HasTrilinearRankAtMost (batchTensor F I (Fin q)) r)
    {p : ℝ} (hp : 0 ≤ p) (hbound : (r : ℝ) < Fintype.card I * (q : ℝ) ^ p) :
    matrixMultiplicationExponent F ≤ ENNReal.ofReal p := by
  let w := (matrixMultiplicationExponent F).toReal
  by_contra! hw
  have hpw : p < w :=
    (ENNReal.ofReal_lt_iff_lt_toReal hp (matrixMultiplicationExponent_ne_top F)).mp hw
  have hwpos : 0 < w := hp.trans_lt hpw
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  let L : ℝ := Fintype.card I
  have hL : 1 < L := by dsimp [L]; exact_mod_cast hI
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hlim : ContinuousAt (fun s : ℝ => ((q : ℝ) * L ^ (1 / s)) ^ w) w := by
    have h₁ : ContinuousAt (fun s : ℝ => 1 / s) w :=
      continuousAt_const.div continuousAt_id hwpos.ne'
    have h₂ : ContinuousAt (fun s : ℝ => L ^ (1 / s)) w :=
      ContinuousAt.rpow continuousAt_const h₁ (Or.inl hL0.ne')
    exact ContinuousAt.rpow_const (ContinuousAt.mul continuousAt_const h₂) (Or.inr hwpos.le)
  have hpoint : (r : ℝ) < ((q : ℝ) * L ^ (1 / w)) ^ w := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hL0.le,
      one_div_mul_cancel hwpos.ne', Real.rpow_one, mul_comm]
    exact hbound.trans_le (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq'.le hpw.le) hL0.le)
  obtain ⟨s, hs, hrs⟩ : ∃ s : ℝ, w < s ∧ (r : ℝ) < ((q : ℝ) * L ^ (1 / s)) ^ w := by
    have he := hlim.tendsto.eventually (Ioi_mem_nhds hpoint)
    have hright : ∀ᶠ s : ℝ in 𝓝[>] w, w < s := self_mem_nhdsWithin
    have he' : ∀ᶠ s in 𝓝[>] w, w < s ∧ (r : ℝ) < ((q : ℝ) * L ^ (1 / s)) ^ w :=
      hright.and (he.filter_mono nhdsWithin_le_nhds)
    exact he'.exists
  let y := L ^ (1 / s)
  have hy : 1 < y := Real.one_lt_rpow hL (one_div_pos.mpr (hwpos.trans hs))
  obtain ⟨v, hwv, hvs⟩ := exists_between hs
  have hvpos : 0 < v := hwpos.trans hwv
  have hyv : y ^ v < L := by
    rw [show y = L ^ (1 / s) from rfl, ← Real.rpow_mul hL0.le]
    conv_rhs => rw [← Real.rpow_one L]
    apply Real.rpow_lt_rpow_of_exponent_lt hL
    rw [one_div, inv_mul_eq_div]
    exact (div_lt_one (hwpos.trans hs)).mpr hvs
  obtain ⟨-, C, hC, N, hN, hR⟩ := hasMatrixMultiplicationRankExponent_of_inf_lt F hvpos
    ((ENNReal.lt_ofReal_iff_toReal_lt (matrixMultiplicationExponent_ne_top F)).mpr hwv)
  have hyT := tendsto_pow_atTop_atTop_of_one_lt hy
  have hsmall : ∀ᶠ n : ℕ in atTop, max (2 * (N : ℝ)) 2 ≤ y ^ n :=
    (tendsto_atTop.1 hyT) _
  have hcost : ∀ᶠ n : ℕ in atTop, C * (y ^ v) ^ n ≤ L ^ n := by
    have hratio : 1 < L / y ^ v := (one_lt_div (by positivity)).mpr hyv
    have he := (tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt hratio)) C
    filter_upwards [he] with n hn
    rw [div_pow] at hn
    exact (le_div_iff₀ (by positivity)).mp hn
  have hgain : ∀ᶠ n : ℕ in atTop, (r : ℝ) ^ n < (((q : ℝ) * y) ^ w) ^ n / 2 ^ w := by
    have hratio : 1 < ((q : ℝ) * y) ^ w / r := (one_lt_div hr').mpr hrs
    have he := (tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt hratio)) (2 ^ w + 1)
    filter_upwards [he] with n hn
    have hn' : (2 : ℝ) ^ w < (((q : ℝ) * y) ^ w / r) ^ n := by linarith
    rw [div_pow, lt_div_iff₀ (by positivity)] at hn'
    exact (lt_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hn')
  obtain ⟨n, hn, hny, hnc, hng⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and (hsmall.and (hcost.and hgain))).exists
  let b := ⌊y ^ n⌋₊
  have hby : (b : ℝ) ≤ y ^ n := Nat.floor_le (by positivity)
  have hhalf : y ^ n / 2 ≤ (b : ℝ) := by
    have hb := Nat.lt_floor_add_one (y ^ n)
    have hn2 := (le_max_right (2 * (N : ℝ)) 2).trans hny
    linarith
  have hbN : N ≤ b := by
    have hh := (le_max_left (2 * (N : ℝ)) 2).trans hny
    exact_mod_cast (show (N : ℝ) ≤ (b : ℝ) by linarith)
  obtain ⟨a, ha, hb⟩ := hR b hbN
  have haI : a ≤ Fintype.card (Fin n → I) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_pow]
    calc
      (a : ℝ) ≤ C * (b : ℝ) ^ v := hb
      _ ≤ C * (y ^ n) ^ v := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hby hvpos.le) hC.le
      _ = C * (y ^ v) ^ n := by
        rw [← Real.rpow_natCast_mul (by positivity), mul_comm (n : ℝ),
          Real.rpow_mul_natCast (by positivity)]
      _ ≤ L ^ n := hnc
  let e : Fin (b * q ^ n) ≃ Fin b × (Fin n → Fin q) :=
    Fintype.equivOfCardEq (by simp)
  have hrank : HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F (b * q ^ n)) (r ^ n) :=
    square_rank_reindex (batch_rank_comp ha (batch_rank_power h n) haI) e.toEmbedding
  have hd : 1 < b * q ^ n := by
    have hb1 := hN.trans hbN
    have hqn : q ≤ q ^ n := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < q) hn
    nlinarith
  have hle := square_rank_exponent_le_log hd (pow_pos hr _) hrank
  have hlt : ((r ^ n : ℕ) : ℝ) < ((b * q ^ n : ℕ) : ℝ) ^ w := by
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow]
    refine hng.trans_le ?_
    rw [← Real.rpow_mul_natCast (by positivity), mul_comm w (n : ℝ),
      Real.rpow_natCast_mul (by positivity), ← Real.div_rpow (by positivity) (by positivity),
      mul_pow]
    apply Real.rpow_le_rpow (by positivity) _ hwpos.le
    rw [show (q : ℝ) ^ n * y ^ n / 2 = (y ^ n / 2) * (q : ℝ) ^ n by ring]
    exact mul_le_mul_of_nonneg_right hhalf (by positivity)
  have hlog : Real.logb ((b * q ^ n : ℕ) : ℝ) ((r ^ n : ℕ) : ℝ) < w :=
    (Real.logb_lt_iff_lt_rpow (by exact_mod_cast hd) (by positivity)).mpr hlt
  exact (not_lt_of_ge hle) ((ENNReal.ofReal_lt_iff_lt_toReal
    (Real.logb_nonneg (by exact_mod_cast hd) (by exact_mod_cast (pow_pos hr n)))
    (matrixMultiplicationExponent_ne_top F)).mpr hlog)

-- The rank-to-circuit direction of the rectangular bridge works over every field.
private theorem circuit_exponent_le_of_rank_exponent {F : Type*} [Field F]
    {p : ℝ} (hp : 0 ≤ p) (h : matrixMultiplicationExponent F ≤ ENNReal.ofReal p) :
    squareMatrixMultiplicationCircuitExponent F ≤ ENNReal.ofReal p := by
  rw [squareMatrixMultiplicationCircuitExponent_le_iff F hp]
  apply DualMatrixMultiplicationBoundsWanted.rank_admissible_circuit
  refine ⟨zero_le_one, hp, fun ε hε => ?_⟩
  obtain ⟨-, C, hC, N, hN, hb⟩ := (matrixMultiplicationExponent_le_iff F p hp).mp h ε hε
  refine ⟨C, hC, N, hN, fun n hn => ?_⟩
  rw [rectangularInnerDimension_one]
  exact hb n hn

/-- Every coordinate lies in exactly one of the three sets. -/
private def IsPartition {J : Type*} (A B C : Finset J) : Prop :=
  ∀ j, (j ∈ A ∧ j ∉ B ∧ j ∉ C) ∨ (j ∉ A ∧ j ∈ B ∧ j ∉ C) ∨ (j ∉ A ∧ j ∉ B ∧ j ∈ C)

private abbrev SubsetOfSize (k : ℕ) :=
  ↥((Finset.univ : Finset (Fin (3 * k))).powersetCard k)

private abbrev BalancedPartition (k : ℕ) :=
  Σ a : SubsetOfSize k, ↥((a.val)ᶜ.powersetCard k)

private def part {k : ℕ} (p : BalancedPartition k) (i : Fin 3) : Finset (Fin (3 * k)) :=
  if i = 0 then p.1.val else if i = 1 then p.2.val else (p.1.val ∪ p.2.val)ᶜ

private theorem parts_partition {k : ℕ} (p : BalancedPartition k) :
    IsPartition (part p 0) (part p 1) (part p 2) := by
  intro j
  have h := (Finset.mem_powersetCard.mp p.2.property).1
  have hh : j ∈ p.2.val → j ∉ p.1.val := fun hj => Finset.mem_compl.mp (h hj)
  simp only [part, ↓reduceIte, Fin.reduceEq, Finset.mem_compl, Finset.mem_union]
  tauto

private theorem part_card {k : ℕ} (p : BalancedPartition k) (i : Fin 3) :
    (part p i).card = k := by
  have hA := (Finset.mem_powersetCard.mp p.1.property).2
  have hB := (Finset.mem_powersetCard.mp p.2.property).2
  have h₂ : Disjoint p.1.val p.2.val := by
    rw [Finset.disjoint_left]
    exact fun j hj hj' => Finset.mem_compl.mp ((Finset.mem_powersetCard.mp p.2.property).1 hj') hj
  fin_cases i
  · exact hA
  · exact hB
  · change (p.1.val ∪ p.2.val)ᶜ.card = k
    rw [Finset.card_compl, Finset.card_union_of_disjoint h₂, Fintype.card_fin, hA, hB]
    omega

private theorem parts_card (k : ℕ) :
    Fintype.card (BalancedPartition k) = (3 * k).choose k * (2 * k).choose k := by
  rw [Fintype.card_sigma]
  have h (p : SubsetOfSize k) : p.valᶜ.card = 2 * k := by
    have := (Finset.mem_powersetCard.mp p.property).2
    simp only [Finset.card_compl, Fintype.card_fin]
    omega
  have hf (p : SubsetOfSize k) : Fintype.card ↥(p.valᶜ.powersetCard k) = (2 * k).choose k := by
    rw [Fintype.card_coe, Finset.card_powersetCard, h]
  simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe,
    Finset.card_powersetCard, Fintype.card_fin, Nat.cast_id]

private theorem parts_ext {k : ℕ} {p q : BalancedPartition k}
    (h0 : part p 0 = part q 0) (h1 : part p 1 = part q 1) : p = q := by
  have hpq : p.1 = q.1 := Subtype.ext h0
  cases p
  cases q
  cases hpq
  congr
  exact Subtype.ext h1

private theorem parts_ext_of_two {k : ℕ} {p q : BalancedPartition k} {i j : Fin 3} (hij : i ≠ j)
    (hi : part p i = part q i) (hj : part p j = part q j) : p = q := by
  have hset (l : Fin 3) : part p l = part q l := by
    ext x
    have hp := parts_partition p x
    have hq := parts_partition q x
    have hix : x ∈ part p i ↔ x ∈ part q i := by rw [hi]
    have hjx : x ∈ part p j ↔ x ∈ part q j := by rw [hj]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> (try exact (hij rfl).elim) <;>
      tauto
  exact parts_ext (hset 0) (hset 1)

private theorem parts_disjoint {k : ℕ} (p : BalancedPartition k) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (part p i) (part p j) := by
  rw [Finset.disjoint_left]
  intro x hi hj
  have hp := parts_partition p x
  fin_cases i <;> fin_cases j <;> (try exact hij rfl) <;> tauto

private theorem part_compl_card {k : ℕ} (p : BalancedPartition k) (i : Fin 3) :
    (part p i)ᶜ.card = 2 * k := by
  simp only [Finset.card_compl, Fintype.card_fin, part_card]
  omega

private theorem partition_fiber_card_le {k : ℕ} (p : BalancedPartition k) (i : Fin 3) :
    Fintype.card {q : BalancedPartition k // part q i = part p i} ≤ (2 * k).choose k := by
  classical
  let j := i + 1
  have hij : i ≠ j := by fin_cases i <;> decide
  let f (q : {q : BalancedPartition k // part q i = part p i}) :
      ↥((part p i)ᶜ.powersetCard k) := ⟨part q.val j, by
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => Finset.mem_compl.mpr ?_, part_card _ _⟩
    rw [← q.property]
    exact fun hx' => Finset.disjoint_left.mp (parts_disjoint q.val hij) hx' hx⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact parts_ext_of_two hij (a.property.trans b.property.symm) (congrArg Subtype.val hab)
  simpa only [Fintype.card_coe, Finset.card_powersetCard, part_compl_card] using
    Fintype.card_le_of_injective f hf

private def collides {k : ℕ} (p q : BalancedPartition k) : Prop :=
  p ≠ q ∧ ∃ i : Fin 3, part p i = part q i

private theorem collision_card_le {k : ℕ} (p : BalancedPartition k)
    [DecidablePred (collides p)] :
    Fintype.card {q // collides p q} ≤ 3 * (2 * k).choose k := by
  classical
  let f (q : {q // collides p q}) :
      Σ i : Fin 3, {q : BalancedPartition k // part q i = part p i} :=
    ⟨q.property.2.choose, q.val, q.property.2.choose_spec.symm⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (congrArg (fun x => x.2.val) h)
  calc
    _ ≤ ∑ i : Fin 3, Fintype.card {q : BalancedPartition k // part q i = part p i} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_le_of_injective f hf
    _ ≤ ∑ _ : Fin 3, (2 * k).choose k :=
      Finset.sum_le_sum fun i _ => partition_fiber_card_le p i
    _ = _ := by simp

private def smallSupport {q : ℕ} : Option (Fin q) → Option (Fin q) → Option (Fin q) → Prop
  | none, some b, some c => b = c
  | some a, none, some c => a = c
  | some a, some b, none => a = b
  | _, _, _ => False

private theorem smallTensor_eq_ite (F : Type u) [Field F] {q : ℕ}
    (a b c : Option (Fin q)) [Decidable (smallSupport a b c)] :
    smallTensor F q a b c = if smallSupport a b c then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> simp [smallTensor, smallSupport]
  all_goals split_ifs with h <;> simp [h]

private theorem smallSupport_none {q : ℕ} {a b c : Option (Fin q)} (h : smallSupport a b c) :
    (a = none ∧ b ≠ none ∧ c ≠ none) ∨ (a ≠ none ∧ b = none ∧ c ≠ none) ∨
      (a ≠ none ∧ b ≠ none ∧ c = none) := by
  cases a <;> cases b <;> cases c <;> simp_all [smallSupport]

private def encode {J D : Type*} [DecidableEq J] (A B : Finset J)
    (a : A → D) (b : B → D) (j : J) : Option D :=
  if hA : j ∈ A then some (a ⟨j, hA⟩) else if hB : j ∈ B then some (b ⟨j, hB⟩) else none

private theorem encode_none_iff {J D : Type*} [DecidableEq J] {A B : Finset J}
    (a : A → D) (b : B → D) (j : J) :
    encode A B a b j = none ↔ j ∉ A ∧ j ∉ B := by
  by_cases hA : j ∈ A <;> by_cases hB : j ∈ B <;> simp [encode, hA, hB]

private theorem batch_rank_of_partitions (F : Type u) [Field F] {k q : ℕ}
    (S : Finset (BalancedPartition k))
    (hInd : ∀ a b c : S, IsPartition (part a.val 0) (part b.val 1) (part c.val 2) →
      a = b ∧ b = c) :
    HasTrilinearRankAtMost (batchTensor F S (Fin (q ^ k)))
      ((q + 2) ^ (3 * k) * (9 * k + 1) ^ 2) := by
  classical
  let e (a : S) (i : Fin 3) : Fin (q ^ k) ≃ (part a.val i → Fin q) :=
    Fintype.equivOfCardEq (by simp [part_card])
  let L (a : S × (Fin (q ^ k) × Fin (q ^ k))) :=
    encode (part a.1.val 1) (part a.1.val 2) (e a.1 1 a.2.1) (e a.1 2 a.2.2)
  let M (b : S × (Fin (q ^ k) × Fin (q ^ k))) :=
    encode (part b.1.val 2) (part b.1.val 0) (e b.1 2 b.2.1) (e b.1 0 b.2.2)
  let R (c : S × (Fin (q ^ k) × Fin (q ^ k))) :=
    encode (part c.1.val 0) (part c.1.val 1) (e c.1 0 c.2.1) (e c.1 1 c.2.2)
  have hn (a : S × (Fin (q ^ k) × Fin (q ^ k))) (j : Fin (3 * k)) :
      (L a j = none ↔ j ∈ part a.1.val 0) ∧
        (M a j = none ↔ j ∈ part a.1.val 1) ∧
        (R a j = none ↔ j ∈ part a.1.val 2) := by
    simp only [L, M, R, encode_none_iff]
    have h := parts_partition a.1.val j
    tauto
  have h := rank_restrict (smallTensor_power_rank F q (3 * k)) L M R
  rw [show 3 * (3 * k) = 9 * k by omega] at h
  convert h using 1
  ext a b c
  simp_rw [smallTensor_eq_ite, Fintype.prod_boole]
  by_cases hs : ∀ j, smallSupport (L a j) (M b j) (R c j)
  · have habc := hInd a.1 b.1 c.1 fun j => by
      have hj := smallSupport_none (hs j)
      have h₁ := (hn a j).1
      have h₂ := (hn b j).2.1
      have h₃ := (hn c j).2.2
      tauto
    obtain ⟨a, a₁, a₂⟩ := a
    obtain ⟨b, b₁, b₂⟩ := b
    obtain ⟨c, c₁, c₂⟩ := c
    dsimp at habc
    obtain ⟨rfl, rfl⟩ := habc
    rw [ite_eq_left hs]
    have h1 : a₂ = b₁ := by
      apply (e a 2).injective
      funext j
      have hp := parts_partition a.val j.val
      have h0 : j.val ∉ part a.val 0 := by have := j.property; tauto
      have h1 : j.val ∉ part a.val 1 := by have := j.property; tauto
      simpa [L, M, R, encode, j.property, h0, h1, smallSupport] using hs j.val
    have h2 : b₂ = c₁ := by
      apply (e a 0).injective
      funext j
      have hp := parts_partition a.val j.val
      have h1 : j.val ∉ part a.val 1 := by have := j.property; tauto
      have h2 : j.val ∉ part a.val 2 := by have := j.property; tauto
      simpa [L, M, R, encode, j.property, h1, h2, smallSupport] using hs j.val
    have h3 : c₂ = a₁ := by
      apply (e a 1).injective
      funext j
      have hp := parts_partition a.val j.val
      have h0 : j.val ∉ part a.val 0 := by have := j.property; tauto
      have h2 : j.val ∉ part a.val 2 := by have := j.property; tauto
      simpa [L, M, R, encode, j.property, h0, h2, smallSupport, eq_comm] using hs j.val
    simp [batchTensor, squareTensor, h1, h2, h3]
  · rw [ite_eq_right hs]
    simp only [batchTensor, squareTensor, ← ite_and, ite_eq_right_iff]
    intro hcoords
    exfalso
    apply hs
    obtain ⟨a, a₁, a₂⟩ := a
    obtain ⟨b, b₁, b₂⟩ := b
    obtain ⟨c, c₁, c₂⟩ := c
    dsimp at hcoords
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := hcoords
    intro j
    rcases parts_partition a.val j with h | h | h <;>
      simp [L, M, R, encode, h.1, h.2.1, h.2.2, smallSupport]

private def mass {G J : Type*} [AddCommMonoid G] (w : J → G) (A : Finset J) : G :=
  ∑ j ∈ A, w j

private theorem partition_mass {G J : Type*} [AddCommMonoid G] [Fintype J]
    {A B C : Finset J} (h : IsPartition A B C) (w : J → G) :
    mass w A + mass w B + mass w C = ∑ j, w j := by
  classical
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun j ha hb => by
    have := h j
    tauto
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun j hab hc => by
    rw [Finset.mem_union] at hab
    have := h j
    tauto
  have hfull : A ∪ B ∪ C = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have := h j
    tauto
  rw [mass, mass, mass, ← Finset.sum_union hAB, ← Finset.sum_union hABC, hfull]

private abbrev Hashes (J : Type*) (m : ℕ) :=
  (J → ZMod (2 * m + 1)) × ZMod (2 * m + 1) × ZMod (2 * m + 1)

private def hashX {k m : ℕ} (h : Hashes (Fin (3 * k)) m) (p : BalancedPartition k) :=
  h.2.1 + mass h.1 (part p 0)

private def hashY {k m : ℕ} (h : Hashes (Fin (3 * k)) m) (p : BalancedPartition k) :=
  h.2.2 + mass h.1 (part p 1)

private def hits {k m : ℕ} (B : Finset (ZMod (2 * m + 1))) (h : Hashes (Fin (3 * k)) m)
    (p : BalancedPartition k) : Prop :=
  hashX h p ∈ B ∧ hashX h p = hashY h p

private theorem two_cancel_zmod {m : ℕ} {a b : ZMod (2 * m + 1)} (h : a + a = b + b) :
    a = b := by
  have hm : (2 : ZMod (2 * m + 1)) * (m + 1) = 1 := by
    calc
      _ = ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) + 1 := by push_cast; ring
      _ = _ := by simp
  have hh := congrArg (fun x => ((m : ZMod (2 * m + 1)) + 1) * x) h
  rwa [← two_mul a, ← two_mul b, ← mul_assoc, ← mul_assoc,
    mul_comm _ (2 : ZMod (2 * m + 1)), hm, one_mul, one_mul] at hh

private theorem hash_levels_eq {k m : ℕ} {B : Finset (ZMod (2 * m + 1))}
    {h : Hashes (Fin (3 * k)) m} {p q : BalancedPartition k}
    (hp : hits B h p) (hq : hits B h q) (hc : collides p q) :
    hashX h p = hashX h q := by
  obtain ⟨-, i, hi⟩ := hc
  fin_cases i
  · exact congrArg (fun A => h.2.1 + mass h.1 A) hi
  · exact hp.2.trans ((congrArg (fun A => h.2.2 + mass h.1 A) hi).trans hq.2.symm)
  · apply two_cancel_zmod
    have hp' := partition_mass (parts_partition p) h.1
    have hq' := partition_mass (parts_partition q) h.1
    change part p 2 = part q 2 at hi
    rw [hi] at hp'
    have he : hashX h p + hashY h p = hashX h q + hashY h q := by
      unfold hashX hashY
      linear_combination hp' - hq'
    rwa [← hp.2, ← hq.2] at he

private theorem hits_card {m k : ℕ} (B : Finset (ZMod (2 * m + 1)))
    (p : BalancedPartition k) [DecidablePred fun h => hits B h p] :
    Fintype.card {h : Hashes (Fin (3 * k)) m // hits B h p} =
      B.card * (2 * m + 1) ^ (3 * k) := by
  let e : {h : Hashes (Fin (3 * k)) m // hits B h p} ≃
      B × (Fin (3 * k) → ZMod (2 * m + 1)) :=
    { toFun := fun h => (⟨hashX h.val p, h.property.1⟩, h.val.1)
      invFun := fun x => ⟨(x.2, x.1.val - mass x.2 (part p 0),
        x.1.val - mass x.2 (part p 1)), by
        simpa only [hits, hashX, hashY, sub_add_cancel, and_true] using x.1.property⟩
      left_inv := fun h => by
        apply Subtype.ext
        simp only [hashX, add_sub_cancel_right]
        have hh := h.property.2
        unfold hashX hashY at hh
        rw [hh, add_sub_cancel_right]
      right_inv := fun x => by
        rcases x with ⟨x, w⟩
        simp [hashX] }
  rw [Fintype.card_congr e]
  simp [ZMod.card]

private theorem mass_difference_injective {G J : Type*} [AddCommGroup G]
    {A B : Finset J} {j : J} (hj : ¬ (j ∈ A ↔ j ∈ B))
    {w v : J → G} (hv : ∀ x, x ≠ j → w x = v x)
    (hw : mass w A = mass w B) (hv' : mass v A = mass v B) :
    w = v := by
  classical
  have hsum (D : Finset J) : mass w (D.erase j) = mass v (D.erase j) :=
    Finset.sum_congr rfl fun x hx => hv x (Finset.mem_erase.mp hx).1
  have hOne (D E : Finset J) (hD : j ∈ D) (hE : j ∉ E)
      (hw' : mass w D = mass w E) (hv'' : mass v D = mass v E) : w j = v j := by
    have hD₁ := Finset.sum_erase_add D w hD
    have hD₂ := Finset.sum_erase_add D v hD
    have hE₁ := hsum E
    rw [Finset.erase_eq_of_notMem hE] at hE₁
    change mass w (D.erase j) + w j = mass w D at hD₁
    change mass v (D.erase j) + v j = mass v D at hD₂
    exact add_left_cancel (hD₁.trans (hw'.trans (hE₁.trans
      (hv''.symm.trans (hD₂.symm.trans (by rw [hsum D]))))))
  have hj' : w j = v j := by
    by_cases ha : j ∈ A
    · exact hOne A B ha (fun hb => hj (iff_of_true ha hb)) hw hv'
    · exact hOne B A (by by_contra hb; exact hj (iff_of_false ha hb)) ha hw.symm hv'.symm
  funext x
  by_cases hx : x = j
  · rwa [hx]
  · exact hv x hx

private theorem pair_hits_card_le {m k : ℕ} (B : Finset (ZMod (2 * m + 1)))
    {p q : BalancedPartition k} (hc : collides p q)
    [DecidablePred fun h => hits B h p ∧ hits B h q] :
    Fintype.card {h : Hashes (Fin (3 * k)) m // hits B h p ∧ hits B h q} ≤
      B.card * (2 * m + 1) ^ (3 * k - 1) := by
  classical
  have hne : part p 0 ≠ part q 0 ∨ part p 1 ≠ part q 1 := by
    by_contra! h
    exact hc.1 (parts_ext h.1 h.2)
  have hOne (i : Fin 3) (hi : i = 0 ∨ i = 1) (hne : part p i ≠ part q i) :
      Fintype.card {h : Hashes (Fin (3 * k)) m // hits B h p ∧ hits B h q} ≤
        B.card * (2 * m + 1) ^ (3 * k - 1) := by
    obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ part p i ↔ j ∈ part q i) := by
      by_contra! hh
      exact hne (Finset.ext hh)
    let f (h : {h : Hashes (Fin (3 * k)) m // hits B h p ∧ hits B h q}) :
        B × (↥((Finset.univ : Finset (Fin (3 * k))).erase j) → ZMod (2 * m + 1)) :=
      (⟨hashX h.val p, h.property.1.1⟩, fun x => h.val.1 x.val)
    have hmass (h : {h : Hashes (Fin (3 * k)) m // hits B h p ∧ hits B h q}) :
        mass h.val.1 (part p i) = mass h.val.1 (part q i) := by
      have hh := hash_levels_eq h.property.1 h.property.2 hc
      rcases hi with rfl | rfl
      · exact add_left_cancel hh
      · exact add_left_cancel (h.property.1.2.symm.trans (hh.trans h.property.2.2))
    have hf : Function.Injective f := by
      intro a b hab
      have hfun := congrArg Prod.snd hab
      have htag : hashX a.val p = hashX b.val p :=
        congrArg (fun x => x.1.val) hab
      have hw : a.val.1 = b.val.1 := mass_difference_injective hj
        (fun x hx => congrFun hfun ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩)
        (hmass a) (hmass b)
      apply Subtype.ext
      refine Prod.ext hw (Prod.ext ?_ ?_)
      · unfold hashX at htag
        rw [hw] at htag
        exact add_right_cancel htag
      · have hh := a.property.1.2.symm.trans (htag.trans b.property.1.2)
        unfold hashY at hh
        rw [hw] at hh
        exact add_right_cancel hh
    simpa [ZMod.card] using Fintype.card_le_of_injective f hf
  exact hne.elim (hOne 0 (Or.inl rfl)) (hOne 1 (Or.inr rfl))

private theorem count_isolated {P H : Type*} [Fintype P] [Fintype H] [Nonempty H]
    (hit : H → P → Prop) (adj : P → P → Prop)
    [DecidableRel hit] [DecidableRel adj] {a b d : ℕ}
    (h₁ : ∀ p, a ≤ Fintype.card {h // hit h p})
    (h₂ : ∀ p, Fintype.card {q // adj p q} ≤ d)
    (h₃ : ∀ p q, adj p q → Fintype.card {h // hit h p ∧ hit h q} ≤ b) :
    ∃ h, Fintype.card P * a ≤ Fintype.card H *
      (Finset.univ.filter fun p => hit h p ∧ ∀ q, adj p q → ¬ hit h q).card +
      Fintype.card P * d * b := by
  classical
  let Isolated (h : H) (p : P) := hit h p ∧ ∀ q, adj p q → ¬ hit h q
  let Hits := Σ p : P, {h // hit h p}
  let IsolatedHits := Σ h : H, {p // Isolated h p}
  let Collisions := Σ p : P, Σ q : {q // adj p q}, {h // hit h p ∧ hit h q.val}
  let f (x : Hits) : IsolatedHits ⊕ Collisions :=
    if hx : ∃ q : P, adj x.1 q ∧ hit x.2.val q then
      .inr ⟨x.1, ⟨hx.choose, hx.choose_spec.1⟩, x.2.val, x.2.property, hx.choose_spec.2⟩
    else
      .inl ⟨x.2.val, x.1, x.2.property, fun q hq hhit => hx ⟨q, hq, hhit⟩⟩
  let g : IsolatedHits ⊕ Collisions → Hits
    | .inl ⟨h, p⟩ => ⟨p.val, h, p.property.1⟩
    | .inr ⟨p, _, h⟩ => ⟨p, h.val, h.property.1⟩
  have hf : Function.LeftInverse g f := by
    rintro ⟨p, h⟩
    unfold f
    split <;> rfl
  have hhits : Fintype.card P * a ≤ Fintype.card Hits := by
    rw [Fintype.card_sigma]
    calc
      Fintype.card P * a = ∑ _ : P, a := by simp
      _ ≤ _ := Finset.sum_le_sum fun p _ => h₁ p
  have hcollision : Fintype.card Collisions ≤ Fintype.card P * d * b := by
    simp only [Collisions, Fintype.card_sigma]
    calc
      _ ≤ ∑ p : P, Fintype.card {q // adj p q} * b := by
        apply Finset.sum_le_sum
        intro p _
        calc
          _ ≤ ∑ _ : {q // adj p q}, b :=
            Finset.sum_le_sum fun q _ => h₃ p q.val q.property
          _ = _ := by simp
      _ ≤ ∑ _ : P, d * b :=
        Finset.sum_le_sum fun p _ => Nat.mul_le_mul_right _ (h₂ p)
      _ = _ := by simp [mul_assoc]
  let S (h : H) := Finset.univ.filter (Isolated h)
  obtain ⟨h, -, hm⟩ := Finset.exists_max_image Finset.univ (fun h => (S h).card)
    Finset.univ_nonempty
  have hmax : Fintype.card IsolatedHits ≤ Fintype.card H * (S h).card := by
    simp only [IsolatedHits, Fintype.card_sigma, Fintype.card_subtype]
    calc
      _ ≤ ∑ _ : H, (S h).card := Finset.sum_le_sum fun h' _ => hm h' (Finset.mem_univ h')
      _ = _ := by simp
  refine ⟨h, hhits.trans ?_⟩
  have hinj := Fintype.card_le_of_injective f hf.injective
  rw [Fintype.card_sum] at hinj
  exact hinj.trans (add_le_add hmax hcollision)

private theorem assemble_partition {k : ℕ} {A B C : Finset (Fin (3 * k))}
    (h : IsPartition A B C) (hA : A.card = k) (hB : B.card = k) :
    ∃ p : BalancedPartition k, part p 0 = A ∧ part p 1 = B ∧ part p 2 = C := by
  let p : BalancedPartition k :=
    ⟨⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA⟩⟩,
      ⟨B, Finset.mem_powersetCard.mpr ⟨fun j hj => Finset.mem_compl.mpr (by
        have := h j
        tauto), hB⟩⟩⟩
  refine ⟨p, rfl, rfl, ?_⟩
  change (A ∪ B)ᶜ = C
  ext j
  rw [Finset.mem_compl, Finset.mem_union]
  have := h j
  tauto

private theorem exists_partition_family {m k : ℕ} (hk : 1 ≤ k) (hm : 6 * (2 * k).choose k ≤ m)
    (B : Finset (ZMod (2 * m + 1))) (hB : ThreeAPFree (B : Set (ZMod (2 * m + 1)))) :
    ∃ S : Finset (BalancedPartition k),
      (3 * k).choose k * (2 * k).choose k * B.card ≤ 2 * (2 * m + 1) ^ 2 * S.card ∧
      ∀ a b c : S, IsPartition (part a.val 0) (part b.val 1) (part c.val 2) → a = b ∧ b = c := by
  classical
  let M := 2 * m + 1
  have hn : 3 * k - 1 + 1 = 3 * k := by omega
  have hM : 0 < M := by dsimp [M]; omega
  obtain ⟨h, hh⟩ := count_isolated (hits B) collides
    (a := B.card * M ^ (3 * k)) (b := B.card * M ^ (3 * k - 1))
    (d := 3 * (2 * k).choose k)
    (fun p => (hits_card B p).ge) (fun p => collision_card_le p)
    (fun _ _ h => pair_hits_card_le B h)
  let S := Finset.univ.filter fun p => hits B h p ∧ ∀ q, collides p q → ¬ hits B h q
  refine ⟨S, ?_, ?_⟩
  · let C := (3 * k).choose k * (2 * k).choose k
    let v := M ^ (3 * k - 1)
    have hv : 0 < v := pow_pos hM _
    change C * B.card ≤ 2 * M ^ 2 * S.card
    have hcard : Fintype.card (Hashes (Fin (3 * k)) m) = M ^ (3 * k) * M ^ 2 := by
      simp [M, ZMod.card, pow_two]
    have hpow : M ^ (3 * k) = v * M := by rw [← hn, pow_succ]
    rw [hcard, parts_card, hpow] at hh
    change C * (B.card * (v * M)) ≤ v * M * M ^ 2 * S.card +
      C * (3 * (2 * k).choose k) * (B.card * v) at hh
    have hhalf : 2 * (3 * (2 * k).choose k) ≤ M := by
      dsimp [M]
      omega
    have hcancel : C * B.card * M ≤ M * M ^ 2 * S.card +
        C * B.card * (3 * (2 * k).choose k) := by
      apply Nat.le_of_mul_le_mul_right (c := v) (hc := hv)
      convert hh using 1 <;> ring
    have hdouble := Nat.mul_le_mul_left 2 hcancel
    have hcomp := Nat.mul_le_mul_left (C * B.card) hhalf
    apply Nat.le_of_mul_le_mul_right (c := M)
    · nlinarith only [hdouble, hcomp]
    · exact hM
  · intro a b c habc
    obtain ⟨p, hp0, hp1, hp2⟩ := assemble_partition habc (part_card a.val 0) (part_card b.val 1)
    have ha := (Finset.mem_filter.mp a.property).2
    have hb := (Finset.mem_filter.mp b.property).2
    have hc := (Finset.mem_filter.mp c.property).2
    have hmixed := partition_mass habc h.1
    have hcmass := partition_mass (parts_partition c.val) h.1
    have heq : hashX h a.val + hashY h b.val = hashX h c.val + hashY h c.val := by
      unfold hashX hashY
      linear_combination hmixed - hcmass
    rw [← hb.1.2, ← hc.1.2] at heq
    have hac := hB ha.1.1 hc.1.1 hb.1.1 heq
    have hab : hashX h a.val = hashX h b.val := by
      rw [hac] at heq ⊢
      exact (add_left_cancel heq).symm
    have hpX : hashX h p = hashX h a.val := congrArg (fun A => h.2.1 + mass h.1 A) hp0
    have hpY : hashY h p = hashY h b.val := congrArg (fun A => h.2.2 + mass h.1 A) hp1
    have hp : hits B h p := by
      refine ⟨hpX ▸ ha.1.1, ?_⟩
      exact hpX.trans (hab.trans (hb.1.2.trans hpY.symm))
    have ha' : a.val = p := by
      by_contra hh
      exact ha.2 p ⟨hh, 0, hp0.symm⟩ hp
    have hb' : b.val = p := by
      by_contra hh
      exact hb.2 p ⟨hh, 1, hp1.symm⟩ hp
    have hc' : c.val = p := by
      by_contra hh
      exact hc.2 p ⟨hh, 2, hp2.symm⟩ hp
    exact ⟨Subtype.ext (ha'.trans hb'.symm), Subtype.ext (hb'.trans hc'.symm)⟩

private theorem choose_balanced_lower (k : ℕ) :
    (27 / 4 : ℝ) ^ k ≤ (3 * (k : ℝ) + 1) * ((3 * k).choose k : ℝ) := by
  let n := 3 * k
  let t (i : ℕ) := n.choose i * 2 ^ (n - i)
  have hrec (i : ℕ) (hi : i < n) : t (i + 1) * (2 * (i + 1)) = t i * (n - i) := by
    calc
      _ = (n.choose (i + 1) * (i + 1)) * 2 ^ (n - (i + 1) + 1) := by
        unfold t
        rw [pow_succ]
        ring
      _ = _ := by
        rw [Nat.choose_succ_right_eq, show n - (i + 1) + 1 = n - i by omega]
        unfold t
        ring
  have hmax (i : ℕ) : t i ≤ t k := by
    by_cases hi : i ≤ k
    · have hinc (j : ℕ) (hij : i ≤ j) : j ≤ k → t i ≤ t j := by
        induction j, hij using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ j _ ih =>
          intro hj
          apply (ih (by omega)).trans
          apply Nat.le_of_mul_le_mul_right (c := 2 * (j + 1))
          · rw [hrec j (by dsimp [n]; omega)]
            exact Nat.mul_le_mul_left _ (by dsimp [n]; omega)
          · omega
      exact hinc k hi le_rfl
    · have hanti : AntitoneOn t (Set.Ici k) :=
        antitoneOn_nat_Ici_of_succ_le fun j hj => by
          by_cases hjn : j < n
          · apply Nat.le_of_mul_le_mul_right (c := 2 * (j + 1))
            · rw [hrec j hjn]
              exact Nat.mul_le_mul_left _ (by omega)
            · omega
          · simp [t, Nat.choose_eq_zero_of_lt (by omega : n < j + 1)]
      exact hanti (by simp) (Set.mem_Ici.mpr (by omega)) (by omega)
  have hsum : (3 : ℕ) ^ (3 * k) ≤ (3 * k + 1) * ((3 * k).choose k * 2 ^ (2 * k)) := by
    calc
      _ = ∑ i ∈ Finset.range (n + 1), t i := by
        change (1 + 2 : ℕ) ^ n = _
        rw [add_pow]
        apply Finset.sum_congr rfl
        intro j _
        simp [t, mul_comm]
      _ ≤ ∑ _ ∈ Finset.range (n + 1), t k :=
        Finset.sum_le_sum fun i _ => hmax i
      _ = _ := by simp [t, n, show 3 * k - k = 2 * k by omega]
  have hsum' : (27 : ℝ) ^ k ≤ (3 * (k : ℝ) + 1) * (((3 * k).choose k : ℝ) * 4 ^ k) := by
    have hh : (3 : ℝ) ^ (3 * k) ≤ (3 * (k : ℝ) + 1) *
        (((3 * k).choose k : ℝ) * 2 ^ (2 * k)) := by exact_mod_cast hsum
    simpa only [pow_mul, show (3 : ℝ) ^ 3 = 27 by norm_num,
      show (2 : ℝ) ^ 2 = 4 by norm_num] using hh
  rw [div_pow, div_le_iff₀ (by positivity), mul_assoc]
  exact hsum'

private theorem choose_central_lower (k : ℕ) :
    (4 : ℝ) ^ k ≤ (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
  have h : (2 : ℕ) ^ (2 * k) ≤ (2 * k + 1) * (2 * k).choose k := by
    rw [← Nat.sum_range_choose]
    calc
      _ ≤ ∑ _ ∈ Finset.range (2 * k + 1), (2 * k).choose k :=
        Finset.sum_le_sum fun j _ => by
          simpa only [Nat.mul_div_cancel_left k (by decide : 0 < 2)] using
            Nat.choose_le_middle j (2 * k)
      _ = _ := by simp
  rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide] at h
  exact_mod_cast h

private theorem roth_four_lower :
    ∀ᶠ k : ℕ in atTop, (399 / 100 : ℝ) ^ k ≤ (rothNumberNat (4 ^ k) : ℝ) := by
  let δ := Real.log (400 / 399)
  have hδ : 0 < δ := Real.log_pos (by norm_num)
  have h4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlarge := (tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ)))
    (16 * Real.log 4 / δ ^ 2)
  filter_upwards [hlarge] with k hk
  have hk' := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hk
  have hs : Real.sqrt ((k : ℝ) * Real.log 4) ≤ (k : ℝ) * δ / 4 := by
    have hsq : ((k : ℝ) * Real.log 4) ≤ ((k : ℝ) * δ / 4) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg k)]
    exact (Real.sqrt_le_left (by positivity)).mpr hsq
  refine le_trans ?_ (Behrend.roth_lower_bound (N := 4 ^ k))
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  calc
    _ = (4 : ℝ) ^ k * Real.exp (-(k : ℝ) * δ) := by
      rw [neg_mul, ← mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), ← mul_pow]
      norm_num
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      linarith only [hs]

private theorem modular_progression_free {m N : ℕ} (hN : N ≤ m) :
    ∃ B : Finset (ZMod (2 * m + 1)),
      B.card = rothNumberNat N ∧ ThreeAPFree (B : Set (ZMod (2 * m + 1))) := by
  obtain ⟨S, hS, hcard, hfree⟩ := rothNumberNat_spec N
  let f (k : ℕ) : ZMod (2 * m + 1) := k
  have hval (a : ℕ) (ha : a ∈ S) : (f a).val = a :=
    ZMod.val_natCast_of_lt (by have := Finset.mem_range.mp (hS ha); omega)
  refine ⟨S.image f, (Finset.card_image_of_injOn fun a ha b hb hab => ?_).trans hcard, ?_⟩
  · simpa only [hval a ha, hval b hb] using congrArg ZMod.val hab
  · intro a ha b hb c hc he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    have hxy : (f x).val + (f z).val < 2 * m + 1 := by
      rw [hval _ hx, hval _ hz]
      have := Finset.mem_range.mp (hS hx)
      have := Finset.mem_range.mp (hS hz)
      omega
    have hyy : (f y).val + (f y).val < 2 * m + 1 := by
      rw [hval _ hy]
      have := Finset.mem_range.mp (hS hy)
      omega
    apply congrArg f (hfree hx hy hz ?_)
    simpa only [ZMod.val_add_of_lt hxy, ZMod.val_add_of_lt hyy,
      hval _ hx, hval _ hy, hval _ hz] using congrArg ZMod.val he

private theorem eventually_poly_lt_power {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (C : ℝ) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, a ^ k * (C * (k : ℝ) ^ d) < b ^ k := by
  have hlt : 1 < b / a := (one_lt_div ha).mpr hab
  have hC : 0 < 1 / (max C 0 + 1) := by positivity
  have hh := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d hlt).bound hC
  filter_upwards [hh, eventually_ge_atTop (1 : ℕ)] with k hk hk₁
  have hb := ha.trans hab
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) ^ d by positivity),
    abs_of_pos (pow_pos (div_pos hb ha) _)] at hk
  have hk' : (max C 0 + 1) * (k : ℝ) ^ d ≤ (b / a) ^ k := by
    rw [one_div, inv_mul_eq_div] at hk
    simpa only [mul_comm] using (le_div_iff₀ (show 0 < max C 0 + 1 by positivity)).mp hk
  have hlt' : C * (k : ℝ) ^ d < (b / a) ^ k := by
    have hk₀ : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt hk₁
    refine (mul_lt_mul_of_pos_right ?_ (pow_pos hk₀ d)).trans_le hk'
    linarith only [le_max_left C 0]
  rwa [div_pow, lt_div_iff₀ (pow_pos ha _), mul_comm] at hlt'

private theorem numeric_slack : (1000 : ℝ) < (67 / 10) * (8 : ℝ) ^ (241 / 100 : ℝ) := by
  have h : ((10000 : ℝ) / 67) ^ (100 : ℕ) < (8 : ℝ) ^ (241 : ℕ) := by
    norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, show (↑(241 : ℕ) : ℝ) =
    (241 / 100 : ℝ) * ↑(100 : ℕ) by norm_num, Real.rpow_mul (by norm_num)] at h
  have h' : (10000 : ℝ) / 67 < (8 : ℝ) ^ (241 / 100 : ℝ) :=
    (Real.rpow_lt_rpow_iff (by norm_num) (by positivity) (by norm_num)).mp h
  linarith only [h']

private theorem exists_large_partition_family :
    ∃ (k : ℕ) (S : Finset (BalancedPartition k)), 1 ≤ k ∧
      (67 / 10 : ℝ) ^ k ≤ S.card ∧
      (1000 : ℝ) ^ k * (9 * (k : ℝ) + 1) ^ 2 <
        ((67 / 10) * (8 : ℝ) ^ (241 / 100 : ℝ)) ^ k ∧
      ∀ a b c : S, IsPartition (part a.val 0) (part b.val 1) (part c.val 2) → a = b ∧ b = c := by
  have hpol := eventually_poly_lt_power (a := 67 / 10) (b := (27 / 4) * (399 / 400))
    (by norm_num) (by norm_num) 4056 2
  have hcost := eventually_poly_lt_power (by norm_num) numeric_slack 100 2
  obtain ⟨k, hk, hkB, hkP, hkR⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and (roth_four_lower.and (hpol.and hcost))).exists
  let N := 4 ^ k
  obtain ⟨B, hB, hfree⟩ := modular_progression_free (N := N) (m := 6 * N) (by omega)
  have hD : (2 * k).choose k ≤ N := by
    simpa only [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide] using Nat.choose_le_two_pow (2 * k) k
  obtain ⟨S, hS, hInd⟩ := exists_partition_family hk (Nat.mul_le_mul_left 6 hD) B hfree
  refine ⟨k, S, hk, ?_, ?_, hInd⟩
  · have hS' : ((3 * k).choose k : ℝ) * ((2 * k).choose k : ℝ) * (B.card : ℝ) ≤
        2 * (12 * (4 : ℝ) ^ k + 1) ^ 2 * (S.card : ℝ) := by
      have hh : (3 * k).choose k * (2 * k).choose k * B.card ≤
          2 * (12 * 4 ^ k + 1) ^ 2 * S.card := by
        dsimp [N] at hS
        simpa only [← mul_assoc, show (2 : ℕ) * 6 = 12 by decide] using hS
      exact_mod_cast hh
    have hweight : (3 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1) ≤ 12 * (k : ℝ) ^ 2 := by
      have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [sq_nonneg ((k : ℝ) - 1)]
    have hM : (12 * (4 : ℝ) ^ k + 1) ≤ 13 * (4 : ℝ) ^ k := by
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := k)]
    have hB' : (399 / 100 : ℝ) ^ k ≤ B.card := by rwa [hB]
    have hprod := mul_le_mul (mul_le_mul (choose_balanced_lower k) (choose_central_lower k)
      (by positivity) (by positivity)) hB' (by positivity) (by positivity)
    have hmult : ((27 / 4) * (399 / 400) : ℝ) ^ k * (16 : ℝ) ^ k ≤
        4056 * (k : ℝ) ^ 2 * (S.card : ℝ) * (16 : ℝ) ^ k := by
      calc
        _ = (27 / 4 : ℝ) ^ k * (4 : ℝ) ^ k * (399 / 100 : ℝ) ^ k := by
          rw [← mul_pow, ← mul_pow, ← mul_pow]
          norm_num
        _ ≤ _ := hprod
        _ = (3 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1) *
            (((3 * k).choose k : ℝ) * ((2 * k).choose k : ℝ) * (B.card : ℝ)) := by ring
        _ ≤ (12 * (k : ℝ) ^ 2) * (2 * (13 * (4 : ℝ) ^ k) ^ 2 * (S.card : ℝ)) := by
          apply mul_le_mul hweight _ (by positivity) (by positivity)
          apply hS'.trans
          gcongr
        _ = _ := by
          rw [mul_pow, ← pow_mul, mul_comm k, pow_mul]
          norm_num
          ring
    have hgen := le_of_mul_le_mul_right hmult (by positivity)
    rw [mul_comm (4056 * (k : ℝ) ^ 2)] at hgen
    exact le_of_lt (lt_of_mul_lt_mul_right (hkP.trans_le hgen) (by positivity))
  · have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
    apply lt_of_le_of_lt _ hkR
    gcongr
    nlinarith [sq_nonneg ((k : ℝ) - 1)]

/-- **Cohn–Kleinberg–Szegedy–Umans bound on the square exponent.** For every field $F$, the
square matrix multiplication exponent $\omega(F)$ of the arithmetic-circuit model satisfies
$\omega(F) \le 2.41$.

Source: C15a [CKSU2005], group-theoretic bound `2.41`. -/
public theorem cohnKleinbergSzegedyUmans2005Upper :
    ∀ (F : Type u) [Field F],
      squareMatrixMultiplicationCircuitExponent F ≤
        ENNReal.ofReal ((241 : ℝ) / 100)
    := by
  intro F _
  apply circuit_exponent_le_of_rank_exponent (by norm_num)
  obtain ⟨k, S, hk, hsize, hcost, hInd⟩ := exists_large_partition_family
  have hq : 1 < (8 : ℕ) ^ k := one_lt_pow₀ (by decide) (by omega)
  have hI : 1 < Fintype.card S := by
    have h : (1 : ℝ) < S.card :=
      (one_lt_pow₀ (by norm_num) (by omega : k ≠ 0)).trans_le hsize
    have h' : 1 < S.card := by exact_mod_cast h
    simpa only [Fintype.card_coe] using h'
  apply rank_exponent_of_batch hq (by positivity) hI (batch_rank_of_partitions F S hInd)
    (by norm_num)
  push_cast
  rw [pow_mul]
  norm_num
  refine hcost.trans_le ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num), mul_comm _ (k : ℝ),
    Real.rpow_natCast_mul (by norm_num)]
  exact mul_le_mul_of_nonneg_right hsize (by positivity)

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted
