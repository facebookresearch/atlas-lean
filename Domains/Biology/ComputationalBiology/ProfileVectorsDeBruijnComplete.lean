/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijn
public import Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijnCardClosedProfilesIsThetaPrime

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Quasipolynomial counts of ℓ-gram profile vectors

Kiah, Puleo and Milenkovic count the profile vectors of words whose `ℓ`-grams lie in a set `S`
of allowed `ℓ`-grams through the restricted de Bruijn graph `D(S)` and Ehrhart theory. The words,
profiles, graph and integer point sets are those of
`Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijn`: the gram length is `ℓ = k + 1`, a
word of length `n` has `N = n - ℓ + 1 = n - k` gram positions, and every count here is a function
of the word length `n` through `N = n - k`.

The statements assume that `S` is nonempty and that `D(S)` is strongly connected.

* `card_posSolutions_nonnegSolutions_isQuasiPolynomial` (Theorem 3.3): for `n > ℓ`, the counts
  `|𝓔(n;S)|` and `|𝓕(n;S)|` are quasipolynomials in `n` of degree `|S| - |V(S)|` with a common
  period dividing the least common multiple `λ` of the cycle lengths of `D(S)`.
* `card_closedProfiles_isThetaPrime` is proved in
  `Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijnCardClosedProfilesIsThetaPrime`.
* `card_profiles_isThetaPrime`, `card_profilesFrom_isThetaPrime`,
  `card_profilesTo_isThetaPrime` and `card_profilesFromTo_self_isThetaPrime` (Corollary 3.4):
  the order `Θ'(n ^ (|S| - |V(S)|))` for all words, for words with a prescribed first node
  `z ∈ V(S)`, with a prescribed last node `z' ∈ V(S)`, and with prescribed equal first and last
  nodes `z ∈ V(S)`.
* `card_profiles_univ_isThetaPrime`: for the set of all `ℓ`-grams over `q ≥ 1` letters the order
  is `n ^ (q ^ ℓ - q ^ (ℓ - 1))`, for all words and for closed words.

The symbol `Θ'` is `IsThetaPrime`: `f = O(g)`, and `f(n) ≥ c g(n)` for some `c > 0` and all large
`n` with `λ ∣ n - ℓ + 1` for some positive integer `λ`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3 (Theorem 3.3 and Corollary 3.4), with the proof of
Theorem 3.3 by Ehrhart theory in Section 4.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ProfileVectorsDeBruijnWanted

open Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijn
open Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijnCardClosedProfilesIsThetaPrime
open Finset

/-! ### Section 1: Inclusion-exclusion, stars-and-bars, and simplicial fans -/

section SimplicialFan

private lemma incExc_indicator {ι : Type*} (F : Finset ι) (P : ι → Prop)
    [DecidablePred P] :
    (∑ A ∈ F.powerset.filter Finset.Nonempty,
      ((-1 : ℚ) ^ (A.card + 1)) * (if ∀ i ∈ A, P i then (1 : ℚ) else 0)) =
      if ∃ i ∈ F, P i then 1 else 0 := by
  classical
  let G := F.filter P
  have h1 : (∑ A ∈ F.powerset.filter Finset.Nonempty,
      ((-1 : ℚ) ^ (A.card + 1)) * (if ∀ i ∈ A, P i then (1 : ℚ) else 0)) =
      ∑ A ∈ G.powerset.filter Finset.Nonempty, (-1 : ℚ) ^ (A.card + 1) := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun A _ => rfl)
    ext A
    simp only [mem_filter, mem_powerset, Finset.subset_iff, G]
    constructor
    · rintro ⟨⟨hAF, hne⟩, hP⟩
      exact ⟨fun i hi => ⟨hAF hi, hP i hi⟩, hne⟩
    · rintro ⟨hAG, hne⟩
      exact ⟨⟨fun i hi => (hAG hi).1, hne⟩, fun i hi => (hAG hi).2⟩
  rw [h1]
  have hpow : ∑ A ∈ G.powerset, (-1 : ℚ) ^ A.card = if G = ∅ then 1 else 0 := by
    have h : ∑ A ∈ G.powerset, (-1 : ℚ) ^ A.card =
        ∑ m ∈ range (G.card + 1), G.card.choose m • (-1 : ℚ) ^ m :=
      Finset.sum_powerset_apply_card (fun k => (-1 : ℚ) ^ k)
    rw [h]
    have hbin : ∑ m ∈ range (G.card + 1), (G.card.choose m : ℚ) * (-1 : ℚ) ^ m =
        ((-1 : ℚ) + 1) ^ G.card := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    simp only [nsmul_eq_mul]
    rw [hbin]
    by_cases hG : G = ∅
    · rw [hG]; simp
    · have hpos : 0 < G.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hG)
      simp [hG, zero_pow hpos.ne']
  have hsplit : ∑ A ∈ G.powerset, (-1 : ℚ) ^ A.card =
      1 + ∑ A ∈ G.powerset.filter Finset.Nonempty, (-1 : ℚ) ^ A.card := by
    have hmem : (∅ : Finset ι) ∈ G.powerset := Finset.empty_mem_powerset G
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [card_empty, pow_zero]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext A
    simp only [mem_erase, mem_powerset, mem_filter, Finset.nonempty_iff_ne_empty]
    tauto
  have hneg : ∑ A ∈ G.powerset.filter Finset.Nonempty, (-1 : ℚ) ^ (A.card + 1) =
      -(∑ A ∈ G.powerset.filter Finset.Nonempty, (-1 : ℚ) ^ A.card) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [pow_succ]; ring
  rw [hneg]
  have hGne : (∃ i ∈ F, P i) ↔ G ≠ ∅ := by
    simp [G, Finset.nonempty_iff_ne_empty.symm, Finset.Nonempty]
  split_ifs with h
  · have hG : G ≠ ∅ := hGne.mp h
    have hpow0 : ∑ A ∈ G.powerset, (-1 : ℚ) ^ A.card = 0 := by simpa [hG] using hpow
    linarith
  · have hG : G = ∅ := by
      by_contra hne
      exact h (hGne.mpr hne)
    have hpow1 : ∑ A ∈ G.powerset, (-1 : ℚ) ^ A.card = 1 := by simp [hG]
    linarith

private lemma starsAndBars_card : ∀ (t M : ℕ), 0 < t →
    ((Fintype.piFinset (fun _ : Fin t => range (M + 1))).filter
      (fun q => ∑ i : Fin t, q i = M)).card = (M + t - 1).choose (t - 1) := by
  intro t
  induction t with
  | zero => intro _ h; omega
  | succ t ih =>
    intro M _
    cases t with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right]
      have hsing : (Fintype.piFinset (fun _ : Fin 1 => range (M + 1))).filter
          (fun q => ∑ i : Fin 1, q i = M) = {fun _ => M} := by
        ext q
        simp only [mem_filter, Fintype.mem_piFinset, mem_range, Fin.sum_univ_one, mem_singleton]
        constructor
        · rintro ⟨_, hq⟩
          funext i
          fin_cases i
          exact hq
        · rintro rfl
          exact ⟨fun _ => Nat.lt_succ_self M, rfl⟩
      rw [hsing, card_singleton]
    | succ t =>
      have hpart : ((Fintype.piFinset (fun _ : Fin (t + 2) => range (M + 1))).filter
          (fun q => ∑ i : Fin (t + 2), q i = M)).card =
          ∑ a ∈ range (M + 1),
            ((Fintype.piFinset (fun _ : Fin (t + 1) => range (M - a + 1))).filter
              (fun q => ∑ i : Fin (t + 1), q i = M - a)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun q : Fin (t + 2) → ℕ => q 0)
          (t := range (M + 1))]
        · refine Finset.sum_congr rfl fun a ha => ?_
          have haM : a ≤ M := Nat.lt_succ_iff.mp (mem_range.mp ha)
          refine Finset.card_bij (fun q _ => fun i : Fin (t + 1) => q i.succ) ?_ ?_ ?_
          · intro q hq
            simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hq ⊢
            have hsum : a + ∑ i : Fin (t + 1), q i.succ = M := by
              have := hq.1.2
              rw [Fin.sum_univ_succ, hq.2] at this
              exact this
            refine ⟨fun i => ?_, by omega⟩
            have hle : q i.succ ≤ ∑ j : Fin (t + 1), q j.succ :=
              Finset.single_le_sum (f := fun j : Fin (t + 1) => q j.succ)
                (fun _ _ => Nat.zero_le _) (mem_univ i)
            omega
          · intro q1 hq1 q2 hq2 heq
            simp only [mem_filter] at hq1 hq2
            funext i
            refine Fin.cases ?_ (fun j => congrFun heq j) i
            exact hq1.2.trans hq2.2.symm
          · intro q' hq'
            simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hq'
            refine ⟨Fin.cons a q', ?_, by funext i; simp⟩
            simp only [mem_filter, Fintype.mem_piFinset, mem_range]
            refine ⟨⟨fun i => Fin.cases (by rw [Fin.cons_zero]; omega)
              (fun j => by rw [Fin.cons_succ]; have := hq'.1 j; omega) i, ?_⟩,
              by simp⟩
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            omega
        · intro q hq
          exact (Fintype.mem_piFinset.mp (mem_filter.mp hq).1) 0
      rw [hpart]
      have hsum : ∑ a ∈ range (M + 1),
          ((Fintype.piFinset (fun _ : Fin (t + 1) => range (M - a + 1))).filter
            (fun q => ∑ i : Fin (t + 1), q i = M - a)).card =
          ∑ b ∈ range (M + 1), (b + t).choose t := by
        refine Finset.sum_nbij (fun a => M - a) ?_ ?_ ?_ ?_
        · intro a ha; simp only [mem_range] at ha ⊢; omega
        · intro a1 ha1 a2 ha2 h
          simp only [mem_coe, mem_range] at ha1 ha2
          dsimp only at h; omega
        · intro b hb
          simp only [mem_coe, mem_range] at hb
          exact ⟨M - b, by simp only [mem_coe, mem_range]; omega, by dsimp only; omega⟩
        · intro a _
          have hih := ih (M - a) (Nat.succ_pos t)
          have heq : M - a + (t + 1) - 1 = M - a + t := by omega
          simpa only [heq, Nat.add_sub_cancel] using hih
      rw [hsum]
      have hhockey : ∀ m : ℕ,
          ∑ b ∈ range (m + 1), (b + t).choose t = (m + (t + 1)).choose (t + 1) := by
        intro m
        induction m with
        | zero =>
          simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self]
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          rw [show m + 1 + (t + 1) = (m + t + 1) + 1 by omega,
            show m + (t + 1) = m + t + 1 by omega,
            show m + 1 + t = m + t + 1 by omega,
            Nat.choose_succ_succ (m + t + 1) t, add_comm]
      have h4 : M + (t + 2) - 1 = M + (t + 1) := by omega
      have h5 : t + 2 - 1 = t + 1 := by omega
      rw [h4, h5]
      exact hhockey M

private noncomputable def fallingPoly (m : ℕ) : Polynomial ℚ :=
  ∏ i ∈ range m, (Polynomial.X - Polynomial.C (i : ℚ))

private lemma fallingPoly_eval_nat (m a : ℕ) :
    (fallingPoly m).eval (a : ℚ) = ((a.descFactorial m : ℕ) : ℚ) := by
  induction m with
  | zero => simp [fallingPoly]
  | succ m ih =>
    rw [fallingPoly, Finset.prod_range_succ, Polynomial.eval_mul, ← fallingPoly, ih,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Nat.descFactorial_succ]
    by_cases h : m ≤ a
    · push_cast [Nat.cast_sub h]
      ring
    · have hlt : a < m := by omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul,
        Nat.mul_zero, Nat.cast_zero]

private lemma fallingPoly_eval_choose (m a : ℕ) :
    (fallingPoly m).eval (a : ℚ) / (m.factorial : ℚ) = (a.choose m : ℚ) := by
  rw [fallingPoly_eval_nat, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp

private lemma fallingPoly_eval_lt (m a : ℕ) (ha : a < m) :
    (fallingPoly m).eval (a : ℚ) = 0 := by
  rw [fallingPoly_eval_nat, Nat.descFactorial_eq_zero_iff_lt.mpr ha, Nat.cast_zero]

private def coneSet {S : Type*} {r : ℕ} (v : Fin r → S → ℕ) (σ : Finset (Fin r)) :
    Set (S → ℝ) :=
  {x | ∃ c : Fin r → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, i ∉ σ → c i = 0) ∧
    ∀ s, x s = ∑ i ∈ σ, c i * (v i s : ℝ)}

private def coneSetQ {S : Type*} {r : ℕ} (v : Fin r → S → ℕ) (σ : Finset (Fin r)) :
    Set (S → ℚ) :=
  {x | ∃ c : Fin r → ℚ, (∀ i, 0 ≤ c i) ∧ (∀ i, i ∉ σ → c i = 0) ∧
    ∀ s, x s = ∑ i ∈ σ, c i * (v i s : ℚ)}

private lemma coneSet_mono {S : Type*} {r : ℕ} {v : Fin r → S → ℕ} {τ σ : Finset (Fin r)}
    (h : τ ⊆ σ) : coneSet v τ ⊆ coneSet v σ := by
  rintro x ⟨c, hc0, hc_out, hx⟩
  refine ⟨c, hc0, fun i hi => hc_out i (fun hi' => hi (h hi')), fun s => ?_⟩
  rw [hx s]
  refine Finset.sum_subset h fun i _ hi => ?_
  rw [hc_out i hi, zero_mul]

private lemma coneSet_smul {S : Type*} {r : ℕ} {v : Fin r → S → ℕ} {σ : Finset (Fin r)}
    {x : S → ℝ} (hx : x ∈ coneSet v σ) {a : ℝ} (ha : 0 ≤ a) :
    a • x ∈ coneSet v σ := by
  obtain ⟨c, hc0, hc_out, hxeq⟩ := hx
  refine ⟨fun i => a * c i, fun i => mul_nonneg ha (hc0 i),
    fun i hi => by dsimp only; rw [hc_out i hi, mul_zero], fun s => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hxeq s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma coneSet_add {S : Type*} {r : ℕ} {v : Fin r → S → ℕ} {σ : Finset (Fin r)}
    {x y : S → ℝ} (hx : x ∈ coneSet v σ) (hy : y ∈ coneSet v σ) :
    x + y ∈ coneSet v σ := by
  obtain ⟨c1, hc10, hc1_out, hx1⟩ := hx
  obtain ⟨c2, hc20, hc2_out, hy1⟩ := hy
  refine ⟨fun i => c1 i + c2 i, fun i => add_nonneg (hc10 i) (hc20 i),
    fun i hi => by dsimp only; rw [hc1_out i hi, hc2_out i hi, add_zero], fun s => ?_⟩
  simp only [Pi.add_apply, hx1 s, hy1 s, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma coneSet_zero {S : Type*} {r : ℕ} (v : Fin r → S → ℕ) (σ : Finset (Fin r)) :
    (0 : S → ℝ) ∈ coneSet v σ :=
  ⟨0, fun _ => le_rfl, fun _ _ => rfl, fun _ => by simp⟩

private lemma exists_rat_leftInverse {S : Type*} [Fintype S] {r : ℕ}
    (v : Fin r → S → ℕ) (σ : Finset (Fin r))
    (hli : LinearIndependent ℚ (fun i : σ => fun s : S => (v i s : ℚ))) :
    ∃ L : Matrix σ S ℚ,
      (∀ i : σ, ∀ j : σ, (∑ s : S, L i s * (v j s : ℚ)) = if i = j then 1 else 0) := by
  classical
  let M : (σ → ℚ) →ₗ[ℚ] (S → ℚ) :=
    { toFun := fun c s => ∑ i : σ, c i * (v i s : ℚ)
      map_add' := fun c1 c2 => by funext s; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        funext s; simp [Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker M = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hcomb : ∑ i : σ, c i • (fun s : S => (v i s : ℚ)) = 0 := by
      funext s
      have := congrFun hc s
      simpa [M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    exact funext (Fintype.linearIndependent_iff.mp hli c hcomb)
  obtain ⟨g, hg⟩ := M.exists_leftInverse_of_injective hker
  refine ⟨fun i s => g (Pi.single s 1) i, fun i j => ?_⟩
  have hgj : g (M (Pi.single j 1)) = Pi.single j 1 := LinearMap.congr_fun hg (Pi.single j 1)
  have hMj : M (Pi.single j 1) = ∑ s : S, (v j s : ℚ) • Pi.single s (1 : ℚ) := by
    funext s
    simp [M, Finset.sum_apply, Pi.single_apply]
  have hval := congrFun hgj i
  rw [hMj, map_sum] at hval
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hval
  convert hval using 1
  refine Finset.sum_congr rfl fun s _ => by ring

private lemma coneSet_isClosed {S : Type*} [Finite S] {r : ℕ}
    (v : Fin r → S → ℕ) (σ : Finset (Fin r))
    (hli : LinearIndependent ℚ (fun i : σ => fun s : S => (v i s : ℚ))) :
    IsClosed (coneSet v σ) := by
  classical
  have := Fintype.ofFinite S
  obtain ⟨L, hL⟩ := exists_rat_leftInverse v σ hli
  have hL_real : ∀ i j : σ, (∑ s : S, (L i s : ℝ) * (v j s : ℝ)) = if i = j then 1 else 0 := by
    intro i j
    have h := congrArg (Rat.cast (K := ℝ)) (hL i j)
    push_cast at h
    split_ifs at h ⊢ <;> simpa using h
  have hchar : coneSet v σ =
      {x : S → ℝ | (∀ s : S, x s = ∑ i : σ, (∑ t : S, (L i t : ℝ) * x t) * (v i s : ℝ)) ∧
        ∀ i : σ, 0 ≤ ∑ t : S, (L i t : ℝ) * x t} := by
    ext x
    constructor
    · rintro ⟨c, hc0, _, hx⟩
      have hcoord : ∀ i : σ, ∑ t : S, (L i t : ℝ) * x t = c i := by
        intro i
        simp_rw [hx, Finset.mul_sum]
        rw [Finset.sum_comm]
        rw [← Finset.sum_coe_sort σ]
        calc ∑ j : σ, ∑ t : S, (L i t : ℝ) * (c j * (v j t : ℝ))
            = ∑ j : σ, c j * (∑ t : S, (L i t : ℝ) * (v j t : ℝ)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring
          _ = ∑ j : σ, c j * (if i = j then 1 else 0) := by
              refine Finset.sum_congr rfl fun j _ => by rw [hL_real]
          _ = c i := by simp
      refine ⟨fun s => ?_, fun i => by rw [hcoord i]; exact hc0 i⟩
      simp_rw [hcoord]
      rw [hx s, ← Finset.sum_coe_sort σ]
    · rintro ⟨hrec, hpos⟩
      refine ⟨fun i => if hi : i ∈ σ then ∑ t : S, (L ⟨i, hi⟩ t : ℝ) * x t else 0,
        fun i => by
          dsimp only
          split_ifs with hi
          · exact hpos ⟨i, hi⟩
          · exact le_rfl,
        fun i hi => by simp [hi], fun s => ?_⟩
      rw [hrec s, ← Finset.sum_coe_sort σ]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2]
  rw [hchar]
  change IsClosed
    ({x : S → ℝ | ∀ s : S, x s = ∑ i : σ, (∑ t : S, (L i t : ℝ) * x t) * (v i s : ℝ)} ∩
     {x : S → ℝ | ∀ i : σ, 0 ≤ ∑ t : S, (L i t : ℝ) * x t})
  refine IsClosed.inter ?_ ?_
  · have : {x : S → ℝ | ∀ s : S,
        x s = ∑ i : σ, (∑ t : S, (L i t : ℝ) * x t) * (v i s : ℝ)} =
        ⋂ s : S, {x : S → ℝ |
          x s = ∑ i : σ, (∑ t : S, (L i t : ℝ) * x t) * (v i s : ℝ)} := by
      ext x; simp
    rw [this]
    refine isClosed_iInter fun s => isClosed_eq (continuous_apply s) ?_
    fun_prop
  · have : {x : S → ℝ | ∀ i : σ, 0 ≤ ∑ t : S, (L i t : ℝ) * x t} =
        ⋂ i : σ, {x : S → ℝ | 0 ≤ ∑ t : S, (L i t : ℝ) * x t} := by
      ext x; simp
    rw [this]
    refine isClosed_iInter fun i => isClosed_le continuous_const ?_
    fun_prop

private lemma coneSet_rat_iff_real {S : Type*} [Finite S] {r : ℕ}
    (v : Fin r → S → ℕ) (σ : Finset (Fin r))
    (hli : LinearIndependent ℚ (fun i : σ => fun s : S => (v i s : ℚ)))
    (x : S → ℚ) :
    x ∈ coneSetQ v σ ↔ (fun s => (x s : ℝ)) ∈ coneSet v σ := by
  classical
  have := Fintype.ofFinite S
  constructor
  · rintro ⟨c, hc0, hc_out, hx⟩
    refine ⟨fun i => (c i : ℝ), fun i => by dsimp only; exact_mod_cast hc0 i,
      fun i hi => by dsimp only; rw [hc_out i hi]; simp, fun s => ?_⟩
    have := congrArg (Rat.cast (K := ℝ)) (hx s)
    push_cast at this
    exact this
  · rintro ⟨c, hc0, hc_out, hx⟩
    obtain ⟨L, hL⟩ := exists_rat_leftInverse v σ hli
    have hL_real : ∀ i j : σ, (∑ s : S, (L i s : ℝ) * (v j s : ℝ)) = if i = j then 1 else 0 := by
      intro i j
      have h := congrArg (Rat.cast (K := ℝ)) (hL i j)
      push_cast at h
      split_ifs at h ⊢ <;> simpa using h
    have hcoord : ∀ i : σ, ((∑ t : S, L i t * x t : ℚ) : ℝ) = c i := by
      intro i
      push_cast
      simp_rw [hx, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_coe_sort σ]
      calc ∑ j : σ, ∑ t : S, (L i t : ℝ) * (c j * (v j t : ℝ))
          = ∑ j : σ, c j * (∑ t : S, (L i t : ℝ) * (v j t : ℝ)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ j : σ, c j * (if i = j then 1 else 0) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hL_real]
        _ = c i := by simp
    refine ⟨fun i => if hi : i ∈ σ then ∑ t : S, L ⟨i, hi⟩ t * x t else 0,
      fun i => ?_, fun i hi => by simp [hi], fun s => ?_⟩
    · dsimp only
      split_ifs with hi
      · have hcast : ((∑ t : S, L ⟨i, hi⟩ t * x t : ℚ) : ℝ) = c i := hcoord ⟨i, hi⟩
        have hpos : (0 : ℝ) ≤ ((∑ t : S, L ⟨i, hi⟩ t * x t : ℚ) : ℝ) := hcast.symm ▸ hc0 i
        exact_mod_cast hpos
      · exact le_rfl
    · have hreal : (x s : ℝ) = ((∑ i ∈ σ,
          (if hi : i ∈ σ then ∑ t : S, L ⟨i, hi⟩ t * x t else 0) * (v i s : ℚ) : ℚ) : ℝ) := by
        have hxs : (x s : ℝ) = ∑ i ∈ σ, c i * (v i s : ℝ) := hx s
        rw [hxs]
        push_cast
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [hi, ↓reduceDIte, hcoord ⟨i, hi⟩]
      exact_mod_cast hreal

private structure IsSimplicialFan {S : Type*} {r : ℕ} (v : Fin r → S → ℕ)
    (F : Finset (Finset (Fin r))) : Prop where
  indep : ∀ σ ∈ F, LinearIndependent ℚ (fun i : σ => fun s : S => (v i s : ℚ))
  downward : ∀ σ ∈ F, ∀ τ ⊆ σ, τ ∈ F
  inter : ∀ σ ∈ F, ∀ τ ∈ F, coneSet v σ ∩ coneSet v τ = coneSet v (σ ∩ τ)
  cover : (⋃ σ ∈ F, coneSet v σ) = coneSet v Finset.univ

private lemma exists_simplicialFan {S : Type*} [Finite S] :
    ∀ (r : ℕ) (v : Fin r → S → ℕ), (∀ i, ∃ s, 0 < v i s) →
      ∃ F : Finset (Finset (Fin r)), IsSimplicialFan v F := by
  classical
  have := Fintype.ofFinite S
  intro r
  induction r with
  | zero =>
    intro v _
    refine ⟨{∅}, ?_, ?_, ?_, ?_⟩
    · intro σ hσ
      rw [mem_singleton.mp hσ]
      exact linearIndependent_empty_type
    · intro σ hσ τ hτ
      rw [mem_singleton.mp hσ] at hτ
      rw [Finset.subset_empty.mp hτ, mem_singleton]
    · intro σ hσ τ hτ
      rw [mem_singleton.mp hσ, mem_singleton.mp hτ]
      simp
    · ext x
      simp [coneSet]
  | succ r ih =>
    intro v hv_pos
    let v' : Fin r → S → ℕ := fun i => v i.castSucc
    obtain ⟨F0, hF0⟩ := ih v' (fun i => hv_pos i.castSucc)
    let lift : Finset (Fin r) → Finset (Fin (r + 1)) := fun σ => σ.map Fin.castSuccEmb
    let F : Finset (Finset (Fin (r + 1))) := F0.image lift
    let last : Fin (r + 1) := Fin.last r
    let w : S → ℝ := fun s => (v last s : ℝ)
    let Kr : Set (S → ℝ) := ⋃ σ ∈ F, coneSet v σ
    have hlast_not_lift : ∀ σ : Finset (Fin r), last ∉ lift σ := by
      intro σ h
      obtain ⟨i, _, hi⟩ := mem_map.mp h
      exact Fin.castSucc_ne_last i hi
    have hcone_lift : ∀ σ : Finset (Fin r), coneSet v (lift σ) = coneSet v' σ := by
      intro σ
      ext x
      constructor
      · rintro ⟨c, hc0, hc_out, hx⟩
        refine ⟨fun i => c i.castSucc, fun i => hc0 _, fun i hi => hc_out _ ?_, fun s => ?_⟩
        · intro hmem
          obtain ⟨j, hj, hj_eq⟩ := mem_map.mp hmem
          exact hi (Fin.castSucc_injective r hj_eq ▸ hj)
        · rw [hx s, Finset.sum_map]
          rfl
      · rintro ⟨c, hc0, hc_out, hx⟩
        refine ⟨Fin.snoc c 0,
          fun i => Fin.lastCases (by simp) (fun j => by simpa using hc0 j) i,
          fun i hi => Fin.lastCases (by simp) (fun j hj => by
            simp only [Fin.snoc_castSucc]
            exact hc_out j (fun h => hj (mem_map.mpr ⟨j, h, rfl⟩))) i hi,
          fun s => ?_⟩
        rw [hx s, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ => by simp [v']
    have hKr_eq : Kr = coneSet v (Finset.univ.erase last) := by
      have huniv : lift Finset.univ = Finset.univ.erase last := by
        ext i
        simp only [lift, mem_map, mem_univ, true_and, mem_erase, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨j, rfl⟩; exact ⟨Fin.castSucc_ne_last j, trivial⟩
        · intro hi; exact ⟨i.castPred hi.1, Fin.castSucc_castPred i hi.1⟩
      rw [← huniv, hcone_lift, ← hF0.cover]
      ext x
      simp only [Kr, F, Set.mem_iUnion, mem_image, exists_prop]
      constructor
      · rintro ⟨_, ⟨σ, hσ, rfl⟩, hx⟩
        exact ⟨σ, hσ, hcone_lift σ ▸ hx⟩
      · rintro ⟨σ, hσ, hx⟩
        exact ⟨lift σ, ⟨σ, hσ, rfl⟩, (hcone_lift σ).symm ▸ hx⟩
    have hF_indep : ∀ σ ∈ F, LinearIndependent ℚ (fun i : σ => fun s : S => (v i s : ℚ)) := by
      intro σ hσ
      obtain ⟨σ0, hσ0, rfl⟩ := mem_image.mp hσ
      have hli0 := hF0.indep σ0 hσ0
      let e : lift σ0 ≃ σ0 :=
        { toFun := fun ⟨i, hi⟩ => ⟨(mem_map.mp hi).choose, (mem_map.mp hi).choose_spec.1⟩
          invFun := fun ⟨j, hj⟩ => ⟨j.castSucc, mem_map.mpr ⟨j, hj, rfl⟩⟩
          left_inv := fun ⟨i, hi⟩ => Subtype.ext (mem_map.mp hi).choose_spec.2
          right_inv := fun ⟨j, hj⟩ => by
            apply Subtype.ext
            have hmem := mem_map.mpr
              (⟨j, hj, rfl⟩ : ∃ a ∈ σ0, Fin.castSuccEmb a = j.castSucc)
            exact Fin.castSucc_injective r (mem_map.mp hmem).choose_spec.2 }
      convert hli0.comp e e.injective using 1
      funext ⟨i, hi⟩ s
      simp only [e, Function.comp_apply, v']
      exact (congrArg (fun k => (v k s : ℚ)) (mem_map.mp hi).choose_spec.2).symm
    have hF_down : ∀ σ ∈ F, ∀ τ ⊆ σ, τ ∈ F := by
      intro σ hσ τ hτ
      obtain ⟨σ0, hσ0, rfl⟩ := mem_image.mp hσ
      let τ0 : Finset (Fin r) := σ0.filter (fun j => j.castSucc ∈ τ)
      have hτ0_sub : τ0 ⊆ σ0 := Finset.filter_subset _ _
      have hτ_eq : lift τ0 = τ := by
        ext i
        simp only [lift, τ0, mem_map, mem_filter, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨j, ⟨_, hj⟩, rfl⟩; exact hj
        · intro hi
          obtain ⟨j, hj, rfl⟩ := mem_map.mp (hτ hi)
          exact ⟨j, ⟨hj, hi⟩, rfl⟩
      rw [← hτ_eq]
      exact mem_image.mpr ⟨τ0, hF0.downward σ0 hσ0 τ0 hτ0_sub, rfl⟩
    have hF_inter : ∀ σ ∈ F, ∀ τ ∈ F, coneSet v σ ∩ coneSet v τ = coneSet v (σ ∩ τ) := by
      intro σ hσ τ hτ
      obtain ⟨σ0, hσ0, rfl⟩ := mem_image.mp hσ
      obtain ⟨τ0, hτ0, rfl⟩ := mem_image.mp hτ
      have hmap_inter : lift σ0 ∩ lift τ0 = lift (σ0 ∩ τ0) := by
        ext i
        simp only [lift, mem_inter, mem_map, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
          exact ⟨a, ⟨ha, Fin.castSucc_injective r hab ▸ hb⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
      rw [hcone_lift, hcone_lift, hmap_inter, hcone_lift]
      exact hF0.inter σ0 hσ0 τ0 hτ0
    have hKr_closed : IsClosed Kr := by
      have : Kr = ⋃ σ : F, coneSet v σ.1 := by ext x; simp [Kr]
      rw [this]
      exact isClosed_iUnion_of_finite fun σ => coneSet_isClosed v σ.1 (hF_indep σ.1 σ.2)
    have hKr_smul : ∀ x ∈ Kr, ∀ a : ℝ, 0 ≤ a → a • x ∈ Kr := by
      intro x hx a ha
      rw [hKr_eq] at hx ⊢
      exact coneSet_smul hx ha
    have hKr_add : ∀ x ∈ Kr, ∀ y ∈ Kr, x + y ∈ Kr := by
      intro x hx y hy
      rw [hKr_eq] at hx hy ⊢
      exact coneSet_add hx hy
    by_cases hw : w ∈ Kr
    · refine ⟨F, hF_indep, hF_down, hF_inter, ?_⟩
      change Kr = coneSet v Finset.univ
      apply Set.Subset.antisymm
      · rw [hKr_eq]; exact coneSet_mono (Finset.subset_univ _)
      · rintro x ⟨c, hc0, _, hx⟩
        have hsplit : x = c last • w + (fun s => ∑ i ∈ Finset.univ.erase last,
            c i * (v i s : ℝ)) := by
          funext s
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, hx s]
          rw [← Finset.add_sum_erase _ _ (mem_univ last)]
        rw [hsplit]
        refine hKr_add _ (hKr_smul w hw (c last) (hc0 last)) _ ?_
        rw [hKr_eq]
        exact ⟨fun i => if i = last then 0 else c i,
          fun i => by dsimp only; split_ifs <;> [exact le_rfl; exact hc0 i],
          fun i hi => by
            dsimp only
            simp only [mem_erase, mem_univ, and_true, not_not] at hi; simp [hi],
          fun s => Finset.sum_congr rfl fun i hi => by
            have hne : i ≠ last := (mem_erase.mp hi).1
            simp [hne]⟩
    · classical
      let Visible : Finset (Fin (r + 1)) → Prop := fun τ =>
        ∀ x ∈ coneSet v τ, ∀ t : ℝ, 0 < t → t < 1 → ((1 - t) • w + t • x) ∉ Kr
      let F_vis : Finset (Finset (Fin (r + 1))) := F.filter Visible
      let F' : Finset (Finset (Fin (r + 1))) := F ∪ F_vis.image (fun τ => insert last τ)
      have hlast_not_F : ∀ σ ∈ F, last ∉ σ := by
        intro σ hσ
        obtain ⟨σ0, _, rfl⟩ := mem_image.mp hσ
        exact hlast_not_lift σ0
      have hvis_indep : ∀ τ ∈ F_vis,
          LinearIndependent ℚ (fun i : (insert last τ : Finset (Fin (r + 1))) =>
            fun s : S => (v i s : ℚ)) := by
        intro τ hτ
        obtain ⟨hτF, hτV⟩ := mem_filter.mp hτ
        have hliτ := hF_indep τ hτF
        let eIns : {i : (insert last τ : Finset (Fin (r + 1))) //
            i ≠ ⟨last, mem_insert_self last τ⟩} ≃ τ :=
          { toFun := fun ⟨⟨i, hi⟩, hne'⟩ => ⟨i, by
              rcases mem_insert.mp hi with rfl | h
              · exact absurd rfl hne'
              · exact h⟩
            invFun := fun ⟨i, hi⟩ => ⟨⟨i, mem_insert_of_mem hi⟩,
              fun h => by
                have heq : i = last := Subtype.ext_iff.mp h
                exact hlast_not_F τ hτF (heq ▸ hi)⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have hlast_zero : a ⟨last, mem_insert_self last τ⟩ = 0 := by
          by_contra hne
          let b : τ → ℚ := fun i =>
            -(a ⟨i.1, mem_insert_of_mem i.2⟩ / a ⟨last, mem_insert_self last τ⟩)
          have hw_eq : ∀ s : S, (v last s : ℚ) = ∑ i : τ, b i * (v i.1 s : ℚ) := by
            intro s
            have hsum_split : a ⟨last, mem_insert_self last τ⟩ * (v last s : ℚ) +
                ∑ i : τ, a ⟨i.1, mem_insert_of_mem i.2⟩ * (v i.1 s : ℚ) = 0 := by
              have hs := congrFun ha s
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
              rw [Fintype.sum_eq_add_sum_subtype_ne _ ⟨last, mem_insert_self last τ⟩] at hs
              rw [← hs]
              congr 1
              exact (Fintype.sum_equiv eIns _ _ (fun _ => rfl)).symm
            have hsum_neg : ∑ i : τ, -(a ⟨i.1, mem_insert_of_mem i.2⟩ * (v i.1 s : ℚ)) =
                a ⟨last, mem_insert_self last τ⟩ * (v last s : ℚ) := by
              rw [Finset.sum_neg_distrib]; linarith
            calc (v last s : ℚ)
                = (a ⟨last, mem_insert_self last τ⟩ * (v last s : ℚ)) /
                    a ⟨last, mem_insert_self last τ⟩ := by field_simp [hne]
              _ = (∑ i : τ, -(a ⟨i.1, mem_insert_of_mem i.2⟩ * (v i.1 s : ℚ))) /
                    a ⟨last, mem_insert_self last τ⟩ := by rw [hsum_neg]
              _ = ∑ i : τ, b i * (v i.1 s : ℚ) := by
                  rw [div_eq_mul_inv, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => by simp only [b]; ring
          let xN : S → ℝ := fun s => ∑ i ∈ τ,
            (if hi : i ∈ τ then ((max (-b ⟨i, hi⟩) 0 : ℚ) : ℝ) else 0) * (v i s : ℝ)
          let xP : S → ℝ := fun s => ∑ i ∈ τ,
            (if hi : i ∈ τ then ((max (b ⟨i, hi⟩) 0 : ℚ) : ℝ) else 0) * (v i s : ℝ)
          have hxN : xN ∈ coneSet v τ :=
            ⟨fun i => if hi : i ∈ τ then ((max (-b ⟨i, hi⟩) 0 : ℚ) : ℝ) else 0,
              fun i => by dsimp only; split_ifs <;> [exact_mod_cast le_max_right _ _; exact le_rfl],
              fun i hi => by simp [hi], fun s => rfl⟩
          have hxP : xP ∈ coneSet v τ :=
            ⟨fun i => if hi : i ∈ τ then ((max (b ⟨i, hi⟩) 0 : ℚ) : ℝ) else 0,
              fun i => by dsimp only; split_ifs <;> [exact_mod_cast le_max_right _ _; exact le_rfl],
              fun i hi => by simp [hi], fun s => rfl⟩
          have hwx : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • xN = (1 / 2 : ℝ) • xP := by
            funext s
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, xN, xP]
            have hws : (v last s : ℝ) = ∑ i ∈ τ,
                (if hi : i ∈ τ then (b ⟨i, hi⟩ : ℝ) else 0) * (v i s : ℝ) := by
              have h := congrArg (Rat.cast (K := ℝ)) (hw_eq s)
              push_cast at h
              rw [h, ← Finset.sum_coe_sort τ]
              refine Finset.sum_congr rfl fun i _ => by simp [i.2]
            rw [hws, ← mul_add, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun i hi => ?_
            simp only [hi, ↓reduceDIte, ← add_mul]
            congr 1
            have hsplit_b : b ⟨i, hi⟩ + max (-b ⟨i, hi⟩) 0 = max (b ⟨i, hi⟩) 0 := by
              rcases le_total (b ⟨i, hi⟩) 0 with h | h
              · rw [max_eq_right h, max_eq_left (by linarith)]; ring
              · rw [max_eq_left h, max_eq_right (by linarith)]; ring
            exact_mod_cast hsplit_b
          have hmemKr : (1 - (1 / 2 : ℝ)) • w + (1 / 2 : ℝ) • xN ∈ Kr := by
            rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hwx]
            exact hKr_smul xP (Set.mem_biUnion hτF hxP) (1 / 2) (by norm_num)
          exact hτV xN hxN (1 / 2) (by norm_num) (by norm_num) hmemKr
        intro i
        by_cases hi : i.1 = last
        · have : i = ⟨last, mem_insert_self last τ⟩ := Subtype.ext hi
          rw [this]; exact hlast_zero
        · have hiτ : i.1 ∈ τ := by
            rcases mem_insert.mp i.2 with h | h
            · exact absurd h hi
            · exact h
          have hcomb : ∑ j : τ, a ⟨j.1, mem_insert_of_mem j.2⟩ •
              (fun s : S => (v j.1 s : ℚ)) = 0 := by
            funext s
            have hs := congrFun ha s
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs ⊢
            rw [Fintype.sum_eq_add_sum_subtype_ne _ ⟨last, mem_insert_self last τ⟩] at hs
            rw [hlast_zero, zero_mul, zero_add] at hs
            rw [← hs]
            exact (Fintype.sum_equiv eIns _ _ (fun _ => rfl)).symm
          exact Fintype.linearIndependent_iff.mp hliτ _ hcomb ⟨i.1, hiτ⟩
      have hvis_down : ∀ τ ∈ F_vis, ∀ τ' ⊆ τ, τ' ∈ F_vis := by
        intro τ hτ τ' hsub
        obtain ⟨hτF, hτV⟩ := mem_filter.mp hτ
        exact mem_filter.mpr ⟨hF_down τ hτF τ' hsub,
          fun x hx t ht0 ht1 => hτV x (coneSet_mono hsub hx) t ht0 ht1⟩
      have hcone_insert : ∀ τ : Finset (Fin (r + 1)), last ∉ τ → ∀ y : S → ℝ,
          y ∈ coneSet v (insert last τ) ↔ ∃ a : ℝ, 0 ≤ a ∧ ∃ x ∈ coneSet v τ, y = a • w + x := by
        intro τ hnot y
        constructor
        · rintro ⟨c, hc0, hc_out, hy⟩
          refine ⟨c last, hc0 last, fun s => ∑ i ∈ τ, c i * (v i s : ℝ),
            ⟨fun i => if i = last then 0 else c i,
              fun i => by dsimp only; split_ifs <;> [exact le_rfl; exact hc0 i],
              fun i hi => by
                dsimp only
                split_ifs with h
                · rfl
                · exact hc_out i (by simp [h, hi]),
              fun s => Finset.sum_congr rfl fun i hi => by
                have : i ≠ last := fun h => hnot (h ▸ hi)
                simp [this]⟩, ?_⟩
          funext s
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, hy s, Finset.sum_insert hnot]
        · rintro ⟨a, ha, x, ⟨c, hc0, hc_out, hx⟩, rfl⟩
          refine ⟨fun i => if i = last then a else c i,
            fun i => by dsimp only; split_ifs <;> [exact ha; exact hc0 i],
            fun i hi => by
              have hne : i ≠ last := fun h => hi (h ▸ mem_insert_self last τ)
              have hni : i ∉ τ := fun h => hi (mem_insert_of_mem h)
              simp [hne, hc_out i hni],
            fun s => ?_⟩
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, hx s, Finset.sum_insert hnot,
            ite_true]
          congr 1
          refine Finset.sum_congr rfl fun i hi => by
            have : i ≠ last := fun h => hnot (h ▸ hi)
            simp [this]
      have hvis_zero_a : ∀ τ ∈ F_vis, ∀ a : ℝ, 0 ≤ a → ∀ x ∈ coneSet v τ,
          a • w + x ∈ Kr → a = 0 := by
        intro τ hτ a ha x hx hmem
        obtain ⟨_, hτV⟩ := mem_filter.mp hτ
        by_contra hne
        have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
        have h1 : (a / (a + 1)) • w + (1 / (a + 1)) • x ∈ Kr := by
          have heq : (a / (a + 1)) • w + (1 / (a + 1)) • x = (1 / (a + 1)) • (a • w + x) := by
            funext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [heq]
          exact hKr_smul _ hmem _ (by positivity)
        have ht0 : (0 : ℝ) < 1 / (a + 1) := by positivity
        have ht1 : 1 / (a + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        have hsub : 1 - 1 / (a + 1) = a / (a + 1) := by field_simp; ring
        rw [← hsub] at h1
        exact hτV x hx (1 / (a + 1)) ht0 ht1 h1
      refine ⟨F', ?_, ?_, ?_, ?_⟩
      · intro σ hσ
        rcases mem_union.mp hσ with hσF | hσV
        · exact hF_indep σ hσF
        · obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hσV
          exact hvis_indep τ hτ
      · intro σ hσ τ hsub
        rcases mem_union.mp hσ with hσF | hσV
        · exact mem_union_left _ (hF_down σ hσF τ hsub)
        · obtain ⟨σ0, hσ0, rfl⟩ := mem_image.mp hσV
          by_cases hlast : last ∈ τ
          · have hsub0 : τ.erase last ⊆ σ0 := by
              intro i hi
              have h1 := hsub (mem_erase.mp hi).2
              rcases mem_insert.mp h1 with rfl | h
              · exact absurd rfl (mem_erase.mp hi).1
              · exact h
            have hmemV : τ.erase last ∈ F_vis := hvis_down σ0 hσ0 (τ.erase last) hsub0
            rw [← Finset.insert_erase hlast]
            exact mem_union_right _ (mem_image.mpr ⟨τ.erase last, hmemV, rfl⟩)
          · have hsub0 : τ ⊆ σ0 := by
              intro i hi
              rcases mem_insert.mp (hsub hi) with rfl | h
              · exact absurd hi hlast
              · exact h
            exact mem_union_left _ (hF_down σ0 (mem_filter.mp hσ0).1 τ hsub0)
      · intro A hA B hB
        apply Set.Subset.antisymm _ (Set.subset_inter (coneSet_mono inter_subset_left)
          (coneSet_mono inter_subset_right))
        rcases mem_union.mp hA with hAF | hAV <;> rcases mem_union.mp hB with hBF | hBV
        · rw [hF_inter A hAF B hBF]
        · obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hBV
          intro y ⟨hyA, hyB⟩
          obtain ⟨a, ha, x, hx, rfl⟩ :=
            (hcone_insert τ (hlast_not_F τ (mem_filter.mp hτ).1) y).mp hyB
          have ha0 : a = 0 := hvis_zero_a τ hτ a ha x hx (Set.mem_biUnion hAF hyA)
          subst ha0
          simp only [zero_smul, zero_add] at hyA ⊢
          have hinter : A ∩ insert last τ = A ∩ τ := by
            ext i; simp only [mem_inter, mem_insert]
            constructor
            · rintro ⟨hiA, rfl | hiτ⟩
              · exact absurd hiA (hlast_not_F A hAF)
              · exact ⟨hiA, hiτ⟩
            · rintro ⟨hiA, hiτ⟩; exact ⟨hiA, Or.inr hiτ⟩
          rw [hinter, ← hF_inter A hAF τ (mem_filter.mp hτ).1]
          exact ⟨hyA, hx⟩
        · obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hAV
          intro y ⟨hyA, hyB⟩
          obtain ⟨a, ha, x, hx, rfl⟩ :=
            (hcone_insert σ (hlast_not_F σ (mem_filter.mp hσ).1) y).mp hyA
          have ha0 : a = 0 := hvis_zero_a σ hσ a ha x hx (Set.mem_biUnion hBF hyB)
          subst ha0
          simp only [zero_smul, zero_add] at hyB ⊢
          have hinter : insert last σ ∩ B = σ ∩ B := by
            ext i; simp only [mem_inter, mem_insert]
            constructor
            · rintro ⟨rfl | hiσ, hiB⟩
              · exact absurd hiB (hlast_not_F B hBF)
              · exact ⟨hiσ, hiB⟩
            · rintro ⟨hiσ, hiB⟩; exact ⟨Or.inr hiσ, hiB⟩
          rw [hinter, ← hF_inter σ (mem_filter.mp hσ).1 B hBF]
          exact ⟨hx, hyB⟩
        · obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hAV
          obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hBV
          intro y ⟨hyA, hyB⟩
          have hnotσ := hlast_not_F σ (mem_filter.mp hσ).1
          have hnotτ := hlast_not_F τ (mem_filter.mp hτ).1
          obtain ⟨a, ha, x1, hx1, hy1⟩ := (hcone_insert σ hnotσ y).mp hyA
          obtain ⟨b, hb, x2, hx2, hy2⟩ := (hcone_insert τ hnotτ y).mp hyB
          have hab : a = b := by
            rcases le_total a b with hle | hle
            · have heq : (b - a) • w + x2 = x1 := by
                funext s
                have h1 := congrFun hy1 s
                have h2 := congrFun hy2 s
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
                linarith
              have h0 : b - a = 0 := hvis_zero_a τ hτ (b - a) (by linarith) x2 hx2
                (heq.symm ▸ Set.mem_biUnion (mem_filter.mp hσ).1 hx1)
              linarith
            · have heq : (a - b) • w + x1 = x2 := by
                funext s
                have h1 := congrFun hy1 s
                have h2 := congrFun hy2 s
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
                linarith
              have h0 : a - b = 0 := hvis_zero_a σ hσ (a - b) (by linarith) x1 hx1
                (heq.symm ▸ Set.mem_biUnion (mem_filter.mp hτ).1 hx2)
              linarith
          subst hab
          have hx12 : x1 = x2 := by
            funext s
            have h1 := congrFun hy1 s
            have h2 := congrFun hy2 s
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
            linarith
          have hx_int : x1 ∈ coneSet v (σ ∩ τ) := by
            rw [← hF_inter σ (mem_filter.mp hσ).1 τ (mem_filter.mp hτ).1]
            exact ⟨hx1, hx12 ▸ hx2⟩
          have hinter : insert last σ ∩ insert last τ = insert last (σ ∩ τ) := by
            ext i; simp only [mem_inter, mem_insert]; tauto
          rw [hinter, hcone_insert (σ ∩ τ) (fun h => hnotσ (mem_inter.mp h).1)]
          exact ⟨a, ha, x1, hx_int, hy1⟩
      · apply Set.Subset.antisymm
        · exact Set.iUnion₂_subset fun σ _ => coneSet_mono (Finset.subset_univ σ)
        · intro y hy
          by_cases hyK : y ∈ Kr
          · obtain ⟨σ, hσ, hyσ⟩ := Set.mem_iUnion₂.mp hyK
            exact Set.mem_iUnion₂.mpr ⟨σ, mem_union_left _ hσ, hyσ⟩
          · obtain ⟨c, hc0, _, hy_eq⟩ := hy
            let a := c last
            let x : S → ℝ := fun s => ∑ i ∈ Finset.univ.erase last, c i * (v i s : ℝ)
            have hxK : x ∈ Kr := by
              rw [hKr_eq]
              exact ⟨fun i => if i = last then 0 else c i,
                fun i => by dsimp only; split_ifs <;> [exact le_rfl; exact hc0 i],
                fun i hi => by
                  dsimp only
                  simp only [mem_erase, mem_univ, and_true, not_not] at hi; simp [hi],
                fun s => Finset.sum_congr rfl fun i hi => by
                  have : i ≠ last := (mem_erase.mp hi).1; simp [this]⟩
            have hy_split : y = a • w + x := by
              funext s
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, w, x, hy_eq s]
              rw [← Finset.add_sum_erase _ _ (mem_univ last)]
            have ha_pos : 0 < a := by
              rcases eq_or_lt_of_le (hc0 last) with h0 | hpos
              · exfalso; apply hyK; rw [hy_split, show a = 0 from h0.symm, zero_smul, zero_add]
                exact hxK
              · exact hpos
            let γ : ℝ → S → ℝ := fun t => (1 - t) • w + t • x
            let T : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ γ t ∈ Kr}
            have hT_nonempty : T.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, by simpa [γ] using hxK⟩
            have hT_bdd : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
            have hT_closed : IsClosed T := by
              have hcont : Continuous γ :=
                ((continuous_const.sub continuous_id).smul continuous_const).add
                  (continuous_id.smul continuous_const)
              exact isClosed_Icc.inter (hKr_closed.preimage hcont)
            let t0 := sInf T
            have ht0_mem : t0 ∈ T := hT_closed.csInf_mem hT_nonempty hT_bdd
            have ht0_pos : 0 < t0 := by
              rcases eq_or_lt_of_le ht0_mem.1.1 with h0 | hpos
              · exfalso; apply hw; have := ht0_mem.2; simpa [γ, ← h0] using this
              · exact hpos
            have ht0_le1 : t0 ≤ 1 := ht0_mem.1.2
            obtain ⟨σ, hσF, hγσ⟩ := Set.mem_iUnion₂.mp ht0_mem.2
            obtain ⟨d, hd0, hd_out, hγ_eq⟩ := hγσ
            let τ : Finset (Fin (r + 1)) := σ.filter (fun i => 0 < d i)
            have hτ_sub : τ ⊆ σ := Finset.filter_subset _ _
            have hτF : τ ∈ F := hF_down σ hσF τ hτ_sub
            have hγτ : γ t0 ∈ coneSet v τ := by
              refine ⟨fun i => if i ∈ τ then d i else 0,
                fun i => by dsimp only; split_ifs <;> [exact hd0 i; exact le_rfl],
                fun i hi => by simp [hi], fun s => ?_⟩
              rw [hγ_eq s]
              rw [← Finset.sum_subset hτ_sub]
              · refine Finset.sum_congr rfl fun i hi => by simp [hi]
              · intro i hiσ hiτ
                simp only [τ, mem_filter] at hiτ
                have hd0i : d i = 0 := le_antisymm (not_lt.mp fun h => hiτ ⟨hiσ, h⟩) (hd0 i)
                simp [hd0i]
            have hτ_vis : τ ∈ F_vis := by
              refine mem_filter.mpr ⟨hτF, fun x' hx' s hs0 hs1 hmem => ?_⟩
              obtain ⟨d', hd'0, _, hx'_eq⟩ := hx'
              have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ τ, ε * d' i ≤ d i := by
                by_cases hτe : τ.Nonempty
                · let M : ℝ := 1 + ∑ i ∈ τ, d' i
                  have hM : 0 < M := by
                    have : 0 ≤ ∑ i ∈ τ, d' i := Finset.sum_nonneg fun i _ => hd'0 i
                    linarith
                  have hmin : ∃ m : ℝ, 0 < m ∧ ∀ i ∈ τ, m ≤ d i := by
                    obtain ⟨i0, hi0, hle⟩ := Finset.exists_min_image τ d hτe
                    exact ⟨d i0, (mem_filter.mp hi0).2, hle⟩
                  obtain ⟨m, hm, hmd⟩ := hmin
                  refine ⟨m / M, div_pos hm hM, fun i hi => ?_⟩
                  have hdi' : d' i ≤ M := by
                    have h1 : d' i ≤ ∑ j ∈ τ, d' j :=
                      Finset.single_le_sum (fun j _ => hd'0 j) hi
                    linarith
                  calc m / M * d' i ≤ m / M * M :=
                        mul_le_mul_of_nonneg_left hdi' (div_nonneg hm.le hM.le)
                    _ = m := div_mul_cancel₀ m hM.ne'
                    _ ≤ d i := hmd i hi
                · rw [Finset.not_nonempty_iff_eq_empty] at hτe
                  exact ⟨1, zero_lt_one, fun i hi => by simp [hτe] at hi⟩
              obtain ⟨ε, hε, hε_le⟩ := hε_exists
              let z : S → ℝ := γ t0 - ε • x'
              have hzK : z ∈ Kr := by
                refine Set.mem_biUnion hτF ⟨fun i => if i ∈ τ then d i - ε * d' i else 0,
                  fun i => by
                    dsimp only
                    split_ifs with hi
                    · linarith [hε_le i hi]
                    · exact le_rfl,
                  fun i hi => by simp [hi], fun s => ?_⟩
                simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hγ_eq s, hx'_eq s]
                rw [← Finset.sum_subset hτ_sub]
                · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun i hi => by simp only [hi, ↓reduceIte]; ring
                · intro i hiσ hiτ
                  simp only [τ, mem_filter] at hiτ
                  have : d i = 0 := le_antisymm (not_lt.mp fun h => hiτ ⟨hiσ, h⟩) (hd0 i)
                  simp [this]
              let δ : ℝ := ε * (1 - s) / s
              have hδ : 0 < δ := by positivity
              have hcomb : γ t0 + δ • w = z + (ε / s) • ((1 - s) • w + s • x') := by
                funext p
                simp only [z, δ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                field_simp [hs0.ne']
                ring
              have hγδ : γ t0 + δ • w ∈ Kr := by
                rw [hcomb]
                exact hKr_add z hzK _ (hKr_smul _ hmem _ (by positivity))
              let t1 : ℝ := t0 / (1 + δ)
              have ht1_mem : t1 ∈ T := by
                refine ⟨⟨by positivity, ?_⟩, ?_⟩
                · rw [div_le_one (by linarith)]; linarith
                · have hscale : γ t1 = (1 / (1 + δ)) • (γ t0 + δ • w) := by
                    funext p
                    simp only [γ, t1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                    field_simp [show (1 + δ : ℝ) ≠ 0 by linarith]
                    ring
                  rw [hscale]
                  exact hKr_smul _ hγδ _ (by positivity)
              have ht1_lt : t1 < t0 := by
                rw [div_lt_iff₀ (by linarith)]
                nlinarith
              exact not_lt.mpr (csInf_le hT_bdd ht1_mem) ht1_lt
            have hy_t : 1 / (a + 1) < t0 := by
              by_contra hle
              push Not at hle
              have hy_comb : y = (a + 1) • γ (1 / (a + 1)) := by
                funext s
                simp only [γ, hy_split, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                field_simp [show (a + 1 : ℝ) ≠ 0 by linarith]
                ring
              have h1 : γ (1 / (a + 1)) ∈ Kr := by
                by_cases h1eq : t0 = 1
                · have : 1 / (a + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
                  linarith
                · have h1m : 0 < 1 - t0 :=
                    lt_of_le_of_ne (by linarith) (by intro h; apply h1eq; linarith)
                  let θ : ℝ := (1 / (a + 1) - t0) / (1 - t0)
                  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) h1m.le
                  have hθ1 : θ ≤ 1 := by
                    rw [div_le_one h1m]
                    have : 1 / (a + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
                    linarith
                  have hlin : γ (1 / (a + 1)) = (1 - θ) • γ t0 + θ • x := by
                    funext s
                    simp only [γ, θ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                    field_simp [h1m.ne']
                    ring
                  rw [hlin]
                  exact hKr_add _ (hKr_smul _ ht0_mem.2 _ (by linarith)) _
                    (hKr_smul _ hxK _ hθ0)
              exact hyK (hy_comb ▸ hKr_smul _ h1 _ (by linarith))
            refine Set.mem_iUnion₂.mpr ⟨insert last τ,
              mem_union_right _ (mem_image.mpr ⟨τ, hτ_vis, rfl⟩), ?_⟩
            rw [hcone_insert τ (hlast_not_F τ hτF)]
            let α : ℝ := a - (1 - t0) / t0
            have hα : 0 ≤ α := by
              have : 1 < t0 * (a + 1) := by
                have := (div_lt_iff₀ (by linarith : (0 : ℝ) < a + 1)).mp hy_t
                linarith
              rw [show α = (t0 * (a + 1) - 1) / t0 by
                simp only [α]; field_simp [ht0_pos.ne']; ring]
              exact div_nonneg (by linarith) ht0_pos.le
            refine ⟨α, hα, (1 / t0) • γ t0, coneSet_smul hγτ (by positivity), ?_⟩
            funext s
            simp only [hy_split, γ, α, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [ht0_pos.ne']
            ring

/-! ### Section 2: Quasipolynomiality of a single simplicial cone and a pointed cone -/

private def coneInt {S : Type*} [Fintype S] {r : ℕ} (v : Fin r → S → ℕ) (σ : Finset (Fin r))
    (N : ℕ) : Set (S → ℕ) :=
  {u | ∑ s : S, u s = N ∧ (fun s => (u s : ℚ)) ∈ coneSetQ v σ}

private lemma coneInt_finite {S : Type*} [Fintype S] {r : ℕ}
    (v : Fin r → S → ℕ) (σ : Finset (Fin r)) (N : ℕ) :
    (coneInt v σ N).Finite := by
  classical
  let box : Finset (S → ℕ) := Fintype.piFinset fun _ => range (N + 1)
  refine box.finite_toSet.subset fun u hu => ?_
  rw [mem_coe, Fintype.mem_piFinset]
  intro s
  have hle : u s ≤ ∑ t : S, u t := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ s)
  rw [hu.1] at hle
  exact mem_range.mpr (by omega)

private lemma simplicialCone_count_isPoly_mod {S : Type*} [Fintype S] {r : ℕ}
    (v : Fin r → S → ℕ) (σ : Finset (Fin r)) (hσne : σ.Nonempty)
    (hli : LinearIndependent ℚ (fun i : σ => fun s : S => (v i s : ℚ)))
    (L : ℕ) (hL : 0 < L)
    (hdvd : ∀ i ∈ σ, 0 < (∑ s : S, v i s) ∧ (∑ s : S, v i s) ∣ L) :
    ∃ P : ℕ → Polynomial ℚ, ∀ N : ℕ,
      ((coneInt v σ N).ncard : ℚ) = (P (N % L)).eval (N : ℚ) := by
  classical
  let degV : Fin r → ℕ := fun i => ∑ s : S, v i s
  let mult : σ → ℕ := fun i => L / degV i.1
  have hmult_mul : ∀ i : σ, mult i * degV i.1 = L := fun i =>
    Nat.div_mul_cancel (hdvd i.1 i.2).2
  have hmult_pos : ∀ i : σ, 0 < mult i := fun i => by
    have h1 := hmult_mul i
    by_contra h0
    have : mult i = 0 := by omega
    rw [this, zero_mul] at h1
    omega
  obtain ⟨Linv, hLinv⟩ := exists_rat_leftInverse v σ hli
  have hLinv_apply : ∀ (c : Fin r → ℚ) (i : σ),
      ∑ s : S, Linv i s * (∑ j ∈ σ, c j * (v j s : ℚ)) = c i.1 := by
    intro c i
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_coe_sort σ]
    calc ∑ j : σ, ∑ s : S, Linv i s * (c j.1 * (v j.1 s : ℚ))
        = ∑ j : σ, c j.1 * (∑ s : S, Linv i s * (v j.1 s : ℚ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ j : σ, c j.1 * (if i = j then 1 else 0) :=
          Finset.sum_congr rfl fun j _ => by rw [hLinv i j]
      _ = c i.1 := by simp
  let maxCoord : S → ℕ := fun s => ∑ i : σ, mult i * v i.1 s
  let box : Finset (S → ℕ) := Fintype.piFinset fun s => range (maxCoord s + 1)
  let fund : Finset (S → ℕ) := box.filter fun w =>
    (∀ s : S, (w s : ℚ) = ∑ i : σ, (∑ t : S, Linv i t * (w t : ℚ)) * (v i.1 s : ℚ)) ∧
    (∀ i : σ, 0 ≤ ∑ t : S, Linv i t * (w t : ℚ) ∧
      ∑ t : S, Linv i t * (w t : ℚ) < (mult i : ℚ))
  have hfund_deg_lt : ∀ w ∈ fund, ∑ s : S, w s < σ.card * L := by
    intro w hw
    have ⟨hrec, hbd⟩ := (mem_filter.mp hw).2
    have hq : ((∑ s : S, w s : ℕ) : ℚ) < ((σ.card * L : ℕ) : ℚ) := by
      push_cast
      calc ∑ s : S, (w s : ℚ)
          = ∑ s : S, ∑ i : σ, (∑ t : S, Linv i t * (w t : ℚ)) * (v i.1 s : ℚ) :=
            Finset.sum_congr rfl fun s _ => hrec s
        _ = ∑ i : σ, (∑ t : S, Linv i t * (w t : ℚ)) * (degV i.1 : ℚ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
            simp [degV]
        _ < ∑ i : σ, (mult i : ℚ) * (degV i.1 : ℚ) := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
              ⟨⟨hσne.choose, hσne.choose_spec⟩⟩) fun i _ => ?_
            exact mul_lt_mul_of_pos_right (hbd i).2 (by exact_mod_cast (hdvd i.1 i.2).1)
        _ = ∑ _i : σ, (L : ℚ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact_mod_cast hmult_mul i
        _ = (σ.card : ℚ) * (L : ℚ) := by simp
    exact_mod_cast hq
  let t := σ.card
  have ht : 0 < t := hσne.card_pos
  let P : ℕ → Polynomial ℚ := fun rem =>
    ∑ w ∈ fund.filter (fun w => (∑ s : S, w s) % L = rem),
      (fallingPoly (t - 1)).comp
        ((Polynomial.X - Polynomial.C ((∑ s : S, w s : ℕ) : ℚ)) *
          Polynomial.C ((L : ℚ)⁻¹) + Polynomial.C ((t - 1 : ℕ) : ℚ)) *
        Polynomial.C (((t - 1).factorial : ℚ)⁻¹)
  refine ⟨P, fun N => ?_⟩
  have hLne : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  let M : ℕ := N / L
  let R : ℕ := N % L
  have hNMR : N = M * L + R := (Nat.div_add_mod N L).symm.trans (by rw [mul_comm])
  -- Bijection between `coneInt v σ N` and pairs `(w, q)` with `w ∈ fund`, `∑ w + L * ∑ q = N`
  let pairs : Finset ((S → ℕ) × (σ → ℕ)) :=
    (fund ×ˢ (Fintype.piFinset fun _ : σ => range (N + 1))).filter
      fun p => (∑ s : S, p.1 s) + L * (∑ i : σ, p.2 i) = N
  have hncard_eq : (coneInt v σ N).ncard = pairs.card := by
    have hfin := coneInt_finite v σ N
    rw [← Set.ncard_coe_finset pairs]
    symm
    refine Set.ncard_congr
      (fun p _ => fun s : S => p.1 s + ∑ i : σ, p.2 i * (mult i * v i.1 s)) ?_ ?_ ?_
    · rintro ⟨w, q⟩ hp
      simp only [mem_coe, pairs, mem_filter, mem_product, Fintype.mem_piFinset, mem_range] at hp
      obtain ⟨⟨hw, _⟩, hdeg⟩ := hp
      have ⟨hrec, hbd⟩ := (mem_filter.mp hw).2
      refine ⟨?_, ?_⟩
      · calc ∑ s : S, (w s + ∑ i : σ, q i * (mult i * v i.1 s))
            = (∑ s : S, w s) + ∑ i : σ, q i * (mult i * degV i.1) := by
              rw [Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [degV, Finset.mul_sum]
          _ = (∑ s : S, w s) + L * (∑ i : σ, q i) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by rw [hmult_mul i, mul_comm]
          _ = N := hdeg
      · refine ⟨fun i => if hi : i ∈ σ then
            (∑ t : S, Linv ⟨i, hi⟩ t * (w t : ℚ)) + (q ⟨i, hi⟩ : ℚ) * (mult ⟨i, hi⟩ : ℚ)
          else 0,
          fun i => by
            dsimp only
            split_ifs with hi
            · exact add_nonneg (hbd ⟨i, hi⟩).1 (by positivity)
            · exact le_rfl,
          fun i hi => by simp [hi],
          fun s => ?_⟩
        push_cast
        rw [hrec s, ← Finset.sum_coe_sort σ, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [i.2, ↓reduceDIte]
        ring
    · rintro ⟨w1, q1⟩ ⟨w2, q2⟩ hp1 hp2 heq
      simp only [mem_coe, pairs, mem_filter, mem_product] at hp1 hp2
      have hw1 := (mem_filter.mp hp1.1.1).2
      have hw2 := (mem_filter.mp hp2.1.1).2
      have hcoord : ∀ i : σ,
          (∑ t : S, Linv i t * (w1 t : ℚ)) + (q1 i : ℚ) * (mult i : ℚ) =
          (∑ t : S, Linv i t * (w2 t : ℚ)) + (q2 i : ℚ) * (mult i : ℚ) := by
        intro i
        have h1 : ∀ s : S, ((w1 s + ∑ j : σ, q1 j * (mult j * v j.1 s) : ℕ) : ℚ) =
            ∑ j ∈ σ, (if hj : j ∈ σ then
              (∑ t : S, Linv ⟨j, hj⟩ t * (w1 t : ℚ)) + (q1 ⟨j, hj⟩ : ℚ) * (mult ⟨j, hj⟩ : ℚ)
            else 0) * (v j s : ℚ) := by
          intro s; push_cast; rw [hw1.1 s, ← Finset.sum_coe_sort σ, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by simp only [j.2, ↓reduceDIte]; ring
        have h2 : ∀ s : S, ((w2 s + ∑ j : σ, q2 j * (mult j * v j.1 s) : ℕ) : ℚ) =
            ∑ j ∈ σ, (if hj : j ∈ σ then
              (∑ t : S, Linv ⟨j, hj⟩ t * (w2 t : ℚ)) + (q2 ⟨j, hj⟩ : ℚ) * (mult ⟨j, hj⟩ : ℚ)
            else 0) * (v j s : ℚ) := by
          intro s; push_cast; rw [hw2.1 s, ← Finset.sum_coe_sort σ, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by simp only [j.2, ↓reduceDIte]; ring
        have hL1 := hLinv_apply (fun j => if hj : j ∈ σ then
          (∑ t : S, Linv ⟨j, hj⟩ t * (w1 t : ℚ)) + (q1 ⟨j, hj⟩ : ℚ) * (mult ⟨j, hj⟩ : ℚ) else 0) i
        have hL2 := hLinv_apply (fun j => if hj : j ∈ σ then
          (∑ t : S, Linv ⟨j, hj⟩ t * (w2 t : ℚ)) + (q2 ⟨j, hj⟩ : ℚ) * (mult ⟨j, hj⟩ : ℚ) else 0) i
        simp only [i.2, ↓reduceDIte] at hL1 hL2
        rw [← hL1, ← hL2]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← h1 s, ← h2 s, congrFun heq s]
      have hq : q1 = q2 := by
        funext i
        have hc := hcoord i
        have hm : (0 : ℚ) < (mult i : ℚ) := by exact_mod_cast hmult_pos i
        have h10 := (hw1.2 i).1
        have h11 := (hw1.2 i).2
        have h20 := (hw2.2 i).1
        have h21 := (hw2.2 i).2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((q1 i : ℚ) + 1) ≤ (q2 i : ℚ) := by exact_mod_cast hlt
          nlinarith
        · have : ((q2 i : ℚ) + 1) ≤ (q1 i : ℚ) := by exact_mod_cast hgt
          nlinarith
      subst hq
      have hw : w1 = w2 := by
        funext s
        have h := congrFun heq s
        dsimp only at h
        omega
      exact Prod.ext hw rfl
    · intro u hu
      obtain ⟨huN, c, hc0, hc_out, hu_eq⟩ := hu
      let q : σ → ℕ := fun i => ⌊c i.1 / (mult i : ℚ)⌋₊
      have hq_le : ∀ i : σ, (q i : ℚ) * (mult i : ℚ) ≤ c i.1 := by
        intro i
        have hm : (0 : ℚ) < (mult i : ℚ) := by exact_mod_cast hmult_pos i
        have := Nat.floor_le (div_nonneg (hc0 i.1) hm.le)
        exact (le_div_iff₀ hm).mp this
      have hq_lt : ∀ i : σ, c i.1 - (q i : ℚ) * (mult i : ℚ) < (mult i : ℚ) := by
        intro i
        have hm : (0 : ℚ) < (mult i : ℚ) := by exact_mod_cast hmult_pos i
        have := Nat.lt_floor_add_one (c i.1 / (mult i : ℚ))
        have h1 : c i.1 < ((q i : ℚ) + 1) * (mult i : ℚ) := (div_lt_iff₀ hm).mp this
        linarith
      let w : S → ℕ := fun s => u s - ∑ i : σ, q i * (mult i * v i.1 s)
      have hw_sub : ∀ s : S, ∑ i : σ, q i * (mult i * v i.1 s) ≤ u s := by
        intro s
        have hq' : ((∑ i : σ, q i * (mult i * v i.1 s) : ℕ) : ℚ) ≤ (u s : ℚ) := by
          have hus : (u s : ℚ) = ∑ i ∈ σ, c i * (v i s : ℚ) := hu_eq s
          rw [hus, ← Finset.sum_coe_sort σ]
          push_cast
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := hq_le i
          have h2 : (0 : ℚ) ≤ (v i.1 s : ℚ) := Nat.cast_nonneg _
          nlinarith
        exact_mod_cast hq'
      have hw_eq_rat : ∀ s : S, (w s : ℚ) =
          ∑ i : σ, (c i.1 - (q i : ℚ) * (mult i : ℚ)) * (v i.1 s : ℚ) := by
        intro s
        simp only [w]
        have hus : (u s : ℚ) = ∑ i ∈ σ, c i * (v i s : ℚ) := hu_eq s
        rw [Nat.cast_sub (hw_sub s), hus, ← Finset.sum_coe_sort σ]
        push_cast
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hw_coord : ∀ i : σ, ∑ t : S, Linv i t * (w t : ℚ) =
          c i.1 - (q i : ℚ) * (mult i : ℚ) := by
        intro i
        have h := hLinv_apply (fun j => if hj : j ∈ σ then
          c j - (q ⟨j, hj⟩ : ℚ) * (mult ⟨j, hj⟩ : ℚ) else 0) i
        simp only [i.2, ↓reduceDIte] at h
        rw [← h]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hw_eq_rat s, ← Finset.sum_coe_sort σ]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by simp [j.2]
      have hw_fund : w ∈ fund := by
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun s => ?_, ?_, ?_⟩
        · have hlt : (w s : ℚ) ≤ (maxCoord s : ℚ) := by
            rw [hw_eq_rat s]
            simp only [maxCoord]
            push_cast
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_right (hq_lt i).le (Nat.cast_nonneg _)
          have hle : w s ≤ maxCoord s := by exact_mod_cast hlt
          exact mem_range.mpr (by omega)
        · intro s
          rw [hw_eq_rat s]
          exact Finset.sum_congr rfl fun i _ => by rw [hw_coord i]
        · intro i
          rw [hw_coord i]
          exact ⟨by linarith [hq_le i], hq_lt i⟩
      have hdeg_eq : (∑ s : S, w s) + L * (∑ i : σ, q i) = N := by
        calc (∑ s : S, w s) + L * (∑ i : σ, q i)
            = (∑ s : S, w s) + ∑ i : σ, q i * (mult i * degV i.1) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by rw [hmult_mul i, mul_comm]
          _ = ∑ s : S, (w s + ∑ i : σ, q i * (mult i * v i.1 s)) := by
              rw [Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => by simp only [degV, Finset.mul_sum]
          _ = ∑ s : S, u s := Finset.sum_congr rfl fun s _ => Nat.sub_add_cancel (hw_sub s)
          _ = N := huN
      refine ⟨(w, q), ?_, funext fun s => Nat.sub_add_cancel (hw_sub s)⟩
      simp only [mem_coe, pairs, mem_filter, mem_product, Fintype.mem_piFinset, mem_range]
      refine ⟨⟨hw_fund, fun i => ?_⟩, hdeg_eq⟩
      have hle : q i ≤ ∑ j : σ, q j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      have h1 : 1 * q i ≤ L * ∑ j : σ, q j := Nat.mul_le_mul hL hle
      omega
  rw [hncard_eq]
  -- Evaluate `pairs.card` by fiber over `w ∈ fund`
  have hfiber : (pairs.card : ℚ) =
      ∑ w ∈ fund.filter (fun w => (∑ s : S, w s) % L = R),
        ((fallingPoly (t - 1)).eval
          (((N : ℚ) - ((∑ s : S, w s : ℕ) : ℚ)) * (L : ℚ)⁻¹ + ((t - 1 : ℕ) : ℚ)) *
          (((t - 1).factorial : ℚ)⁻¹)) := by
    have hcard_sum : pairs.card =
        ∑ w ∈ fund.filter (fun w => (∑ s : S, w s) % L = R),
          ((Fintype.piFinset fun _ : σ => range (N + 1)).filter
            fun q => (∑ s : S, w s) + L * (∑ i : σ, q i) = N).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (t := fund.filter (fun w => (∑ s : S, w s) % L = R))]
      · refine Finset.sum_congr rfl fun w hw => ?_
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · rintro ⟨w', q⟩ hp
          obtain ⟨hp1, hweq⟩ := mem_filter.mp hp
          dsimp only at hweq
          subst hweq
          obtain ⟨hwq, hdeg⟩ := mem_filter.mp hp1
          exact mem_filter.mpr ⟨(mem_product.mp hwq).2, hdeg⟩
        · rintro ⟨w1, q1⟩ hp1 ⟨w2, q2⟩ hp2 hq
          simp only [mem_filter] at hp1 hp2
          exact Prod.ext (hp1.2.trans hp2.2.symm) hq
        · intro q hq
          obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
          refine ⟨(w, q), ?_, rfl⟩
          exact mem_filter.mpr
            ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hw).1, hq1⟩, hq2⟩, rfl⟩
      · rintro ⟨w, q⟩ hp
        obtain ⟨hwq, hdeg⟩ := mem_filter.mp hp
        have hwF : w ∈ fund := (mem_product.mp hwq).1
        refine mem_filter.mpr ⟨hwF, ?_⟩
        change (∑ s : S, w s) % L = N % L
        rw [← hdeg, Nat.add_mul_mod_self_left]
    rw [hcard_sum]
    push_cast
    refine Finset.sum_congr rfl fun w hw => ?_
    have ⟨hwF, hwMod⟩ := mem_filter.mp hw
    let D := ∑ s : S, w s
    let QD := D / L
    have hD_lt : D < t * L := hfund_deg_lt w hwF
    have hQD_lt : QD < t := (Nat.div_lt_iff_lt_mul hL).mpr hD_lt
    have hD_eq : D = QD * L + R := by
      have := Nat.div_add_mod D L
      rw [hwMod, mul_comm] at this
      exact this.symm
    have harg : ((N : ℚ) - ∑ s : S, (w s : ℚ)) * (L : ℚ)⁻¹ = (M : ℚ) - (QD : ℚ) := by
      have hND : (N : ℚ) - (D : ℚ) = ((M : ℚ) - (QD : ℚ)) * (L : ℚ) := by
        have h1 : (N : ℚ) = (M : ℚ) * (L : ℚ) + (R : ℚ) := by exact_mod_cast hNMR
        have h2 : (D : ℚ) = (QD : ℚ) * (L : ℚ) + (R : ℚ) := by exact_mod_cast hD_eq
        linarith
      have hDcast : ∑ s : S, (w s : ℚ) = (D : ℚ) := by simp [D]
      rw [hDcast, hND, mul_inv_cancel_right₀ hLne]
    rw [harg]
    by_cases hMQ : QD ≤ M
    · let K := M - QD
      have hargK : (M : ℚ) - (QD : ℚ) + ((t - 1 : ℕ) : ℚ) = ((K + t - 1 : ℕ) : ℚ) := by
        have h1 : K + QD = M := Nat.sub_add_cancel hMQ
        have h2 : 1 ≤ t := ht
        have : (M : ℚ) - (QD : ℚ) = (K : ℚ) := by
          have : (K : ℚ) + (QD : ℚ) = (M : ℚ) := by exact_mod_cast h1
          linarith
        rw [this]
        have h3 : K + (t - 1) = K + t - 1 := by omega
        rw [← h3]; push_cast; ring
      rw [hargK, ← div_eq_mul_inv, fallingPoly_eval_choose (t - 1) (K + t - 1)]
      -- Show the filtered finset has cardinality `(K + t - 1).choose (t - 1)`
      have hbij : ((Fintype.piFinset fun _ : σ => range (N + 1)).filter
          fun q => D + L * (∑ i : σ, q i) = N).card =
          ((Fintype.piFinset fun _ : Fin t => range (K + 1)).filter
            fun q => ∑ i : Fin t, q i = K).card := by
        let e : σ ≃ Fin t := Fintype.equivFinOfCardEq (Fintype.card_coe σ)
        refine Finset.card_bij (fun q _ => fun j : Fin t => q (e.symm j)) ?_ ?_ ?_
        · intro q hq
          simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hq ⊢
          have hsum_q : ∑ i : σ, q i = K := by
            have h1 : QD * L + R + L * ∑ i : σ, q i = M * L + R := by
              rw [← hD_eq, ← hNMR]; exact hq.2
            have h2 : (QD + ∑ i : σ, q i) * L = M * L := by linarith
            have h3 : QD + ∑ i : σ, q i = M := Nat.eq_of_mul_eq_mul_right hL h2
            omega
          have hsum_e : ∑ j : Fin t, q (e.symm j) = K := by
            rw [← hsum_q]
            exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
          refine ⟨fun j => ?_, hsum_e⟩
          have hle : q (e.symm j) ≤ ∑ j' : Fin t, q (e.symm j') :=
            Finset.single_le_sum (f := fun j' : Fin t => q (e.symm j'))
              (fun _ _ => Nat.zero_le _) (mem_univ j)
          omega
        · intro q1 _ q2 _ heq
          funext i
          have := congrFun heq (e i)
          simpa using this
        · intro q' hq'
          simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hq'
          refine ⟨fun i => q' (e i), ?_, by funext j; simp⟩
          simp only [mem_filter, Fintype.mem_piFinset, mem_range]
          have hsum_e : ∑ i : σ, q' (e i) = K := by
            rw [← hq'.2]
            exact Fintype.sum_equiv e _ _ (fun _ => rfl)
          refine ⟨fun i => ?_, ?_⟩
          · have h1 : q' (e i) ≤ K := Nat.lt_succ_iff.mp (hq'.1 (e i))
            have h2 : K ≤ M := Nat.sub_le M QD
            have h3 : M ≤ M * L := Nat.le_mul_of_pos_right M hL
            omega
          · rw [hsum_e, hD_eq, hNMR]
            have : QD + K = M := Nat.add_sub_of_le hMQ
            calc QD * L + R + L * K = (QD + K) * L + R := by ring
              _ = M * L + R := by rw [this]
      rw [hbij, starsAndBars_card t K ht]
    · -- Case `M < QD`: no solutions, and `0 ≤ M + t - 1 - QD < t - 1` so `fallingPoly` vanishes!
      have hlt : M < QD := by omega
      have hempty : ((Fintype.piFinset fun _ : σ => range (N + 1)).filter
          fun q => D + L * (∑ i : σ, q i) = N) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        simp only [mem_filter] at hq
        have h1 : QD * L + R + L * ∑ i : σ, q i = M * L + R := by
          rw [← hD_eq, ← hNMR]; exact hq.2
        have h2 : QD * L ≤ M * L := by omega
        have h3 : QD ≤ M := Nat.le_of_mul_le_mul_right h2 hL
        omega
      rw [hempty, card_empty, Nat.cast_zero]
      have hQD_le : QD ≤ t - 1 := Nat.le_sub_one_of_lt hQD_lt
      have ha_lt : M + (t - 1) - QD < t - 1 :=
        Nat.sub_lt_left_of_lt_add (le_trans hQD_le (Nat.le_add_left _ _))
          (Nat.add_lt_add_right hlt _)
      have harg_a : (M : ℚ) - (QD : ℚ) + ((t - 1 : ℕ) : ℚ) = ((M + (t - 1) - QD : ℕ) : ℚ) := by
        have h1 : M + (t - 1) - QD + QD = M + (t - 1) :=
          Nat.sub_add_cancel (le_trans hQD_le (Nat.le_add_left _ _))
        have h2 : ((M + (t - 1) - QD : ℕ) : ℚ) + (QD : ℚ) = (M : ℚ) + ((t - 1 : ℕ) : ℚ) := by
          exact_mod_cast h1
        linarith
      rw [harg_a, fallingPoly_eval_lt (t - 1) (M + (t - 1) - QD) ha_lt, zero_mul]
  rw [hfiber]
  simp only [P, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rfl

private lemma cone_count_isPoly_mod {S : Type*} [Fintype S] {r : ℕ}
    (v : Fin r → S → ℕ) (L : ℕ) (hL : 0 < L)
    (hdvd : ∀ i : Fin r, 0 < (∑ s : S, v i s) ∧ (∑ s : S, v i s) ∣ L) :
    ∃ P : ℕ → Polynomial ℚ, ∀ N : ℕ, 1 ≤ N →
      ((coneInt v Finset.univ N).ncard : ℚ) = (P (N % L)).eval (N : ℚ) := by
  classical
  have hv_pos : ∀ i : Fin r, ∃ s : S, 0 < v i s := fun i => by
    have hpos := (hdvd i).1
    by_contra h
    push Not at h
    have h0 : ∑ s : S, v i s = 0 := Finset.sum_eq_zero fun s _ => Nat.le_zero.mp (h s)
    omega
  obtain ⟨F, hF⟩ := exists_simplicialFan r v hv_pos
  have hpoly_sub : ∀ σ ∈ F, ∃ P : ℕ → Polynomial ℚ, ∀ N : ℕ, 1 ≤ N →
      ((coneInt v σ N).ncard : ℚ) = (P (N % L)).eval (N : ℚ) := by
    intro σ hσ
    by_cases hne : σ.Nonempty
    · obtain ⟨P, hP⟩ := simplicialCone_count_isPoly_mod v σ hne (hF.indep σ hσ) L hL
        (fun i _ => hdvd i)
      exact ⟨P, fun N _ => hP N⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨fun _ => 0, fun N hN => ?_⟩
      have hempty : coneInt v ∅ N = ∅ := by
        ext u
        simp only [coneInt, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hsum ⟨c, _, _, hu⟩
        have h0 : ∀ s : S, u s = 0 := fun s => by
          have := hu s
          simp only [Finset.sum_empty] at this
          exact_mod_cast this
        have : ∑ s : S, u s = 0 := Finset.sum_eq_zero fun s _ => h0 s
        omega
      rw [hempty, Set.ncard_empty]
      simp
  choose Pσ hPσ using hpoly_sub
  let Aset := F.powerset.filter Finset.Nonempty
  have hinter_mem : ∀ A (hA : A ∈ Aset), A.inf' (mem_filter.mp hA).2 id ∈ F := by
    intro A hA
    obtain ⟨hAp, hAne⟩ := mem_filter.mp hA
    obtain ⟨σ0, hσ0⟩ := hAne
    exact hF.downward σ0 (mem_powerset.mp hAp hσ0) _ (Finset.inf'_le id hσ0)
  let P : ℕ → Polynomial ℚ := fun rem =>
    ∑ A ∈ Aset.attach,
      Polynomial.C ((-1 : ℚ) ^ (A.1.card + 1)) *
        Pσ (A.1.inf' (mem_filter.mp A.2).2 id) (hinter_mem A.1 A.2) rem
  refine ⟨P, fun N hN => ?_⟩
  let box : Finset (S → ℕ) := Fintype.piFinset fun _ => range (N + 1)
  have hsub_box : ∀ σ : Finset (Fin r), coneInt v σ N ⊆ (box : Set (S → ℕ)) := fun σ u hu =>
    Fintype.mem_piFinset.mpr fun s => by
      have hle : u s ≤ ∑ t : S, u t := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ s)
      rw [hu.1] at hle
      exact mem_range.mpr (by omega)
  have hncard_sum : ∀ σ : Finset (Fin r),
      ((coneInt v σ N).ncard : ℚ) =
        ∑ u ∈ box, if u ∈ coneInt v σ N then (1 : ℚ) else 0 := by
    intro σ
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp only [mem_coe, mem_filter]
    exact ⟨fun hu => ⟨hsub_box σ hu, hu⟩, fun h => h.2⟩
  have hcov_u : ∀ u : S → ℕ, u ∈ coneInt v Finset.univ N ↔ ∃ σ ∈ F, u ∈ coneInt v σ N := by
    intro u
    constructor
    · rintro ⟨huN, huQ⟩
      have huR : (fun s => (u s : ℝ)) ∈ coneSet v Finset.univ := by
        obtain ⟨c, hc0, _, hx⟩ := huQ
        refine ⟨fun i => (c i : ℝ), fun i => by dsimp only; exact_mod_cast hc0 i,
          fun _ h => absurd (mem_univ _) h, fun s => ?_⟩
        have := congrArg (Rat.cast (K := ℝ)) (hx s)
        push_cast at this
        exact this
      rw [← hF.cover] at huR
      obtain ⟨σ, hσ, huσ⟩ := Set.mem_iUnion₂.mp huR
      exact ⟨σ, hσ, huN, (coneSet_rat_iff_real v σ (hF.indep σ hσ) (fun s => (u s : ℚ))).mpr huσ⟩
    · rintro ⟨σ, _, huN, huQ⟩
      refine ⟨huN, ?_⟩
      obtain ⟨c, hc0, hc_out, hx⟩ := huQ
      refine ⟨c, hc0, fun _ h => absurd (mem_univ _) h, fun s => ?_⟩
      rw [hx s]
      refine Finset.sum_subset (Finset.subset_univ σ) fun i _ hi => by rw [hc_out i hi, zero_mul]
  have hinter_u : ∀ (A : Finset (Finset (Fin r))) (hA : A ∈ Aset) (u : S → ℕ),
      (∀ σ ∈ A, u ∈ coneInt v σ N) ↔
        u ∈ coneInt v (A.inf' (mem_filter.mp hA).2 id) N := by
    intro A hA u
    obtain ⟨hAp, hAne⟩ := mem_filter.mp hA
    have hAp' : ∀ σ ∈ A, σ ∈ F := fun σ hσ => mem_powerset.mp hAp hσ
    have hinf_mem : A.inf' hAne id ∈ F := hinter_mem A hA
    constructor
    · intro hall
      have ⟨σ0, hσ0⟩ := hAne
      have huN : ∑ s : S, u s = N := (hall σ0 hσ0).1
      have hreal : (fun s => (u s : ℝ)) ∈ coneSet v (A.inf' hAne id) := by
        have hgen : ∀ (B : Finset (Finset (Fin r))) (hB : B.Nonempty),
            (∀ σ ∈ B, σ ∈ F) → (∀ σ ∈ B, u ∈ coneInt v σ N) →
              (fun s => (u s : ℝ)) ∈ coneSet v (B.inf' hB id) := by
          intro B hB
          induction hB using Finset.Nonempty.cons_induction with
          | singleton σ =>
            intro hFσ hall
            simp only [Finset.inf'_singleton, id_eq]
            exact (coneSet_rat_iff_real v σ (hF.indep σ (hFσ σ (mem_singleton_self σ)))
              (fun s => (u s : ℚ))).mp (hall σ (mem_singleton_self σ)).2
          | cons σ B hnot hB ih =>
            intro hFB hall
            rw [Finset.inf'_cons hB]
            have hσF : σ ∈ F := hFB σ (mem_cons_self σ B)
            have hBF : B.inf' hB id ∈ F := by
              obtain ⟨τ0, hτ0⟩ := hB
              exact hF.downward τ0 (hFB τ0 (mem_cons_of_mem hτ0)) _ (Finset.inf'_le id hτ0)
            rw [show id σ ⊓ B.inf' hB id = σ ∩ B.inf' hB id from rfl, ← hF.inter σ hσF _ hBF]
            refine ⟨(coneSet_rat_iff_real v σ (hF.indep σ hσF) (fun s => (u s : ℚ))).mp
              (hall σ (mem_cons_self σ B)).2,
              ih (fun τ hτ => hFB τ (mem_cons_of_mem hτ))
                (fun τ hτ => hall τ (mem_cons_of_mem hτ))⟩
        exact hgen A hAne hAp' hall
      exact ⟨huN, (coneSet_rat_iff_real v _ (hF.indep _ hinf_mem) (fun s => (u s : ℚ))).mpr hreal⟩
    · intro hu σ hσ
      refine ⟨hu.1, ?_⟩
      obtain ⟨c, hc0, hc_out, hx⟩ := hu.2
      have hsub : A.inf' hAne id ⊆ σ := Finset.inf'_le id hσ
      refine ⟨c, hc0, fun i hi => hc_out i (fun hi' => hi (hsub hi')), fun s => ?_⟩
      rw [hx s]
      exact Finset.sum_subset hsub fun i _ hi => by rw [hc_out i hi, zero_mul]
  rw [hncard_sum Finset.univ]
  calc (∑ u ∈ box, if u ∈ coneInt v Finset.univ N then (1 : ℚ) else 0)
      = ∑ u ∈ box, if ∃ σ ∈ F, u ∈ coneInt v σ N then (1 : ℚ) else 0 :=
        Finset.sum_congr rfl fun u _ => by simp only [hcov_u u]
    _ = ∑ u ∈ box, ∑ A ∈ Aset,
          ((-1 : ℚ) ^ (A.card + 1)) * (if ∀ σ ∈ A, u ∈ coneInt v σ N then (1 : ℚ) else 0) :=
        Finset.sum_congr rfl fun u _ => by
          dsimp only [Aset]
          convert (incExc_indicator F (fun σ => u ∈ coneInt v σ N)).symm
    _ = ∑ A ∈ Aset.attach, ((-1 : ℚ) ^ (A.1.card + 1)) *
          ∑ u ∈ box, if u ∈ coneInt v (A.1.inf' (mem_filter.mp A.2).2 id) N then
            (1 : ℚ) else 0 := by
        rw [Finset.sum_comm, ← Finset.sum_attach Aset]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by simp only [hinter_u A.1 A.2 u]
    _ = ∑ A ∈ Aset.attach, ((-1 : ℚ) ^ (A.1.card + 1)) *
          ((coneInt v (A.1.inf' (mem_filter.mp A.2).2 id) N).ncard : ℚ) :=
        Finset.sum_congr rfl fun A _ => by rw [hncard_sum]
    _ = (P (N % L)).eval (N : ℚ) := by
        simp only [P, ← Polynomial.coe_evalRingHom, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
        refine Finset.sum_congr rfl fun A _ => ?_
        congr 1
        exact hPσ (A.1.inf' (mem_filter.mp A.2).2 id) (hinter_mem A.1 A.2) N hN

end SimplicialFan

/-! ### Section 3: Cycle decomposition of nonnegative circulations -/

section CycleDecomp

variable {α : Type*} [DecidableEq α] {k : ℕ}

private lemma exists_simple_cycle_of_flow (S : Finset (Fin (k + 1) → α)) (u : S → ℕ)
    (hbal : ∀ v : nodes S,
      ∑ s : S, (if Fin.tail (s : Fin (k + 1) → α) = v.1 then u s else 0) =
        ∑ s : S, (if Fin.init (s : Fin (k + 1) → α) = v.1 then u s else 0))
    (s0 : S) (hs0 : 0 < u s0) :
    ∃ (m : ℕ), 0 < m ∧ m ≤ (nodes S).card ∧
      ∃ (e : Fin m → S),
        Function.Injective (fun i => Fin.init (e i : Fin (k + 1) → α)) ∧
        (∀ i : Fin m, Fin.tail (e i : Fin (k + 1) → α) =
          Fin.init (e (finRotate m i) : Fin (k + 1) → α)) ∧
        (∀ i : Fin m, 0 < u (e i)) := by
  have hnext : ∀ s : S, 0 < u s →
      ∃ s' : S, Fin.init (s' : Fin (k + 1) → α) = Fin.tail (s : Fin (k + 1) → α) ∧ 0 < u s' := by
    intro s hs
    let v : nodes S := ⟨Fin.tail s.1, mem_union_right _ (mem_image_of_mem _ s.2)⟩
    have hpos_in : 0 < ∑ t : S, (if Fin.tail (t : Fin (k + 1) → α) = v.1 then u t else 0) := by
      have h1 : u s ≤
          ∑ t : S, (if Fin.tail (t : Fin (k + 1) → α) = v.1 then u t else 0) := by
        have h2 := Finset.single_le_sum
          (f := fun t : S => if Fin.tail (t : Fin (k + 1) → α) = v.1 then u t else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ s)
        simpa [v] using h2
      omega
    rw [hbal v] at hpos_in
    obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_in.ne'
    split_ifs at ht with heq
    · exact ⟨t, heq, Nat.pos_of_ne_zero ht⟩
    · exact absurd rfl ht
  -- Build an infinite sequence of arcs with `u > 0`
  let step : {s : S // 0 < u s} → {s : S // 0 < u s} := fun x =>
    ⟨(hnext x.1 x.2).choose, (hnext x.1 x.2).choose_spec.2⟩
  let seq : ℕ → {s : S // 0 < u s} := fun n => step^[n] ⟨s0, hs0⟩
  have hseq_link : ∀ n : ℕ,
      Fin.tail ((seq n).1 : Fin (k + 1) → α) = Fin.init ((seq (n + 1)).1 : Fin (k + 1) → α) := by
    intro n
    simp only [seq, Function.iterate_succ_apply', step]
    exact (hnext (step^[n] ⟨s0, hs0⟩).1 (step^[n] ⟨s0, hs0⟩).2).choose_spec.1.symm
  -- By pigeonhole on `nodes S`, some node repeats within `(nodes S).card + 1` steps
  let nodeOf : ℕ → nodes S := fun n =>
    ⟨Fin.init ((seq n).1 : Fin (k + 1) → α),
      mem_union_left _ (mem_image_of_mem _ (seq n).1.2)⟩
  have hrep : ∃ p q : ℕ, p < q ∧ nodeOf p = nodeOf q := by
    have hcard : Fintype.card (nodes S) < Fintype.card (Fin ((nodes S).card + 1)) := by simp
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin ((nodes S).card + 1) => nodeOf i.1) hcard
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a.1, b.1, hlt, heq⟩
    · exact ⟨b.1, a.1, hgt, heq.symm⟩
  -- Pick a pair `(p, q)` with minimal `q - p > 0`
  have hex_diff : ∃ d : ℕ, 0 < d ∧ ∃ p : ℕ, nodeOf p = nodeOf (p + d) := by
    obtain ⟨p, q, hpq, heq⟩ := hrep
    exact ⟨q - p, by omega, p, by rwa [Nat.add_sub_of_le hpq.le]⟩
  classical
  let m := Nat.find hex_diff
  have hm_spec := Nat.find_spec hex_diff
  have hm_pos : 0 < m := hm_spec.1
  obtain ⟨p, hp⟩ := hm_spec.2
  have hm_min : ∀ a b : ℕ, a < b → b - a < m → nodeOf (p + a) ≠ nodeOf (p + b) := by
    intro a b hab hlt heq
    have h1 : 0 < b - a ∧ ∃ p', nodeOf p' = nodeOf (p' + (b - a)) :=
      ⟨by omega, p + a, by rwa [show p + a + (b - a) = p + b by omega]⟩
    exact Nat.find_min hex_diff hlt h1
  let e : Fin m → S := fun i => (seq (p + i.1)).1
  have hinj : Function.Injective (fun i : Fin m => Fin.init (e i : Fin (k + 1) → α)) := by
    intro i j hij
    by_contra hne
    have hnode : nodeOf (p + i.1) = nodeOf (p + j.1) := Subtype.ext hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hm_min i.1 j.1 hlt (by omega) hnode
    · exact hm_min j.1 i.1 hgt (by omega) hnode.symm
  have hlink : ∀ i : Fin m, Fin.tail (e i : Fin (k + 1) → α) =
      Fin.init (e (finRotate m i) : Fin (k + 1) → α) := by
    intro i
    have hrot_eq : ∀ n (hn : 0 < n) (j : Fin n),
        (finRotate n j).1 = if j.1 + 1 < n then j.1 + 1 else 0 := by
      intro n hn j
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [coe_finRotate]
      split_ifs with h1 h2
      · exfalso; have := congrArg Fin.val h1; simp only [Fin.val_last] at this; omega
      · rfl
      · rfl
      · exfalso; apply h1; ext; simp only [Fin.val_last]; omega
    by_cases hlast : i.1 + 1 < m
    · have hrot : (finRotate m i).1 = i.1 + 1 := by
        rw [hrot_eq m hm_pos i, ite_eq_left_iff.mpr fun h => absurd hlast h]
      change Fin.tail ((seq (p + i.1)).1 : Fin (k + 1) → α) =
        Fin.init ((seq (p + (finRotate m i).1)).1 : Fin (k + 1) → α)
      rw [hrot, show p + (i.1 + 1) = (p + i.1) + 1 by omega]
      exact hseq_link (p + i.1)
    · have hi : i.1 + 1 = m := by omega
      have hrot : (finRotate m i).1 = 0 := by
        rw [hrot_eq m hm_pos i, ite_eq_right_iff.mpr fun h => absurd h hlast]
      change Fin.tail ((seq (p + i.1)).1 : Fin (k + 1) → α) =
        Fin.init ((seq (p + (finRotate m i).1)).1 : Fin (k + 1) → α)
      rw [hrot, add_zero, show Fin.tail ((seq (p + i.1)).1 : Fin (k + 1) → α) =
        Fin.init ((seq (p + m)).1 : Fin (k + 1) → α) by
          rw [show p + m = (p + i.1) + 1 by omega]; exact hseq_link (p + i.1)]
      exact (congrArg Subtype.val hp).symm
  have hm_le : m ≤ (nodes S).card := by
    have hcyc : IsCycleLength S m :=
      ⟨hm_pos, fun i => Fin.init (e i : Fin (k + 1) → α), hinj,
        fun i => ⟨(e i).1, (e i).2, rfl, hlink i⟩⟩
    exact hcyc.le_card_nodes
  exact ⟨m, hm_pos, hm_le, e, hinj, hlink, fun i => (seq (p + i.1)).2⟩

private lemma pos_cycleLcm (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty)
    (hS : IsStronglyConnected S) : 0 < cycleLcm S := by
  classical
  -- Build a positive circulation `u` on `S`, extract a simple cycle `m`
  have hflow : ∀ s : S, ∃ u : S → ℕ, 0 < u s ∧
      ∀ v : nodes S,
        ∑ t : S, (if Fin.tail (t : Fin (k + 1) → α) = v.1 then u t else 0) =
          ∑ t : S, (if Fin.init (t : Fin (k + 1) → α) = v.1 then u t else 0) := by
    intro s
    have hpre : Fin.init (s : Fin (k + 1) → α) ∈ nodes S :=
      mem_union_left _ (mem_image_of_mem _ s.2)
    have hpost : Fin.tail (s : Fin (k + 1) → α) ∈ nodes S :=
      mem_union_right _ (mem_image_of_mem _ s.2)
    have hpath : ∀ a b : Fin k → α, Relation.ReflTransGen (Arc S) a b →
        ∃ u : S → ℕ, ∀ v : nodes S,
          (∑ t : S, (if Fin.tail (t : Fin (k + 1) → α) = v.1 then u t else 0)) +
            (if a = v.1 then 1 else 0) =
          (∑ t : S, (if Fin.init (t : Fin (k + 1) → α) = v.1 then u t else 0)) +
            (if b = v.1 then 1 else 0) := by
      intro a b hp
      induction hp with
      | refl => exact ⟨0, fun _ => by simp⟩
      | @tail b c _ harc ih =>
        obtain ⟨u, hu⟩ := ih
        obtain ⟨e, he, hsrc, htgt⟩ := harc
        refine ⟨fun t => u t + if t = ⟨e, he⟩ then 1 else 0, fun v => ?_⟩
        have h1 := hu v
        have hsum_t : (∑ t : S, (if Fin.tail (t : Fin (k + 1) → α) = v.1 then
            u t + if t = ⟨e, he⟩ then 1 else 0 else 0)) =
            (∑ t : S, (if Fin.tail (t : Fin (k + 1) → α) = v.1 then u t else 0)) +
              if c = v.1 then 1 else 0 := by
          have : ∀ t : S, (if Fin.tail (t : Fin (k + 1) → α) = v.1 then
              u t + if t = ⟨e, he⟩ then 1 else 0 else 0) =
              (if Fin.tail (t : Fin (k + 1) → α) = v.1 then u t else 0) +
              (if t = ⟨e, he⟩ then (if c = v.1 then 1 else 0) else 0) := by
            intro t; split_ifs with h2 h3 h4 <;> simp_all
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
        have hsum_i : (∑ t : S, (if Fin.init (t : Fin (k + 1) → α) = v.1 then
            u t + if t = ⟨e, he⟩ then 1 else 0 else 0)) =
            (∑ t : S, (if Fin.init (t : Fin (k + 1) → α) = v.1 then u t else 0)) +
              if b = v.1 then 1 else 0 := by
          have : ∀ t : S, (if Fin.init (t : Fin (k + 1) → α) = v.1 then
              u t + if t = ⟨e, he⟩ then 1 else 0 else 0) =
              (if Fin.init (t : Fin (k + 1) → α) = v.1 then u t else 0) +
              (if t = ⟨e, he⟩ then (if b = v.1 then 1 else 0) else 0) := by
            intro t; split_ifs with h2 h3 h4 <;> simp_all
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
        rw [hsum_t, hsum_i]
        omega
    obtain ⟨u, hu⟩ := hpath _ _ (hS _ hpost _ hpre)
    refine ⟨fun t => u t + if t = s then 1 else 0, by simp, fun v => ?_⟩
    have h1 := hu v
    have hsum_t : (∑ t : S, (if Fin.tail (t : Fin (k + 1) → α) = v.1 then
        u t + if t = s then 1 else 0 else 0)) =
        (∑ t : S, (if Fin.tail (t : Fin (k + 1) → α) = v.1 then u t else 0)) +
          if Fin.tail (s : Fin (k + 1) → α) = v.1 then 1 else 0 := by
      have : ∀ t : S, (if Fin.tail (t : Fin (k + 1) → α) = v.1 then
          u t + if t = s then 1 else 0 else 0) =
          (if Fin.tail (t : Fin (k + 1) → α) = v.1 then u t else 0) +
          (if t = s then (if Fin.tail (s : Fin (k + 1) → α) = v.1 then 1 else 0) else 0) := by
        intro t; split_ifs with h2 h3 h4 <;> simp_all
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
    have hsum_i : (∑ t : S, (if Fin.init (t : Fin (k + 1) → α) = v.1 then
        u t + if t = s then 1 else 0 else 0)) =
        (∑ t : S, (if Fin.init (t : Fin (k + 1) → α) = v.1 then u t else 0)) +
          if Fin.init (s : Fin (k + 1) → α) = v.1 then 1 else 0 := by
      have : ∀ t : S, (if Fin.init (t : Fin (k + 1) → α) = v.1 then
          u t + if t = s then 1 else 0 else 0) =
          (if Fin.init (t : Fin (k + 1) → α) = v.1 then u t else 0) +
          (if t = s then (if Fin.init (s : Fin (k + 1) → α) = v.1 then 1 else 0) else 0) := by
        intro t; split_ifs with h2 h3 h4 <;> simp_all
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
    rw [hsum_t, hsum_i]
    omega
  obtain ⟨s0, hs0⟩ := hne
  obtain ⟨u, hus, hbal⟩ := hflow ⟨s0, hs0⟩
  obtain ⟨m, hm_pos, hm_le, e, hinj, hlink, _⟩ :=
    exists_simple_cycle_of_flow S u hbal ⟨s0, hs0⟩ hus
  have hm_mem : m ∈ (range ((nodes S).card + 1)).filter (IsCycleLength S) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),
      hm_pos, fun i => Fin.init (e i : Fin (k + 1) → α), hinj,
      fun i => ⟨(e i).1, (e i).2, rfl, hlink i⟩⟩
  have hne0 : cycleLcm S ≠ 0 := by
    rw [cycleLcm]
    intro h0
    have hmem0 := Finset.lcm_eq_zero_iff.mp h0
    obtain ⟨x, hx, hx0⟩ := hmem0
    have hxpos := (mem_filter.mp hx).2.1
    simp only [id_eq] at hx0
    omega
  exact Nat.pos_of_ne_zero hne0

private def IsSimpleCycleVec (S : Finset (Fin (k + 1) → α)) (w : S → ℕ) : Prop :=
  ∃ (m : ℕ), 0 < m ∧ m ≤ (nodes S).card ∧
    ∃ (e : Fin m → S),
      Function.Injective (fun i => Fin.init (e i : Fin (k + 1) → α)) ∧
      (∀ i : Fin m, Fin.tail (e i : Fin (k + 1) → α) =
        Fin.init (e (finRotate m i) : Fin (k + 1) → α)) ∧
      ∀ s : S, w s = (Finset.univ.filter fun i : Fin m => e i = s).card

private lemma isSimpleCycleVec_props (S : Finset (Fin (k + 1) → α)) {w : S → ℕ}
    (hw : IsSimpleCycleVec S w) :
    (0 < ∑ s : S, w s) ∧ ((∑ s : S, w s) ∣ cycleLcm S) ∧
    (∀ s : S, w s ≤ 1) ∧
    (∀ v : nodes S,
      ∑ s : S, (if Fin.tail (s : Fin (k + 1) → α) = v.1 then w s else 0) =
        ∑ s : S, (if Fin.init (s : Fin (k + 1) → α) = v.1 then w s else 0)) := by
  classical
  obtain ⟨m, hm_pos, hm_le, e, hinj, hlink, hweq⟩ := hw
  have he_inj : Function.Injective e := fun i j hij => hinj (by simp [hij])
  have hsum : ∑ s : S, w s = m := by
    simp_rw [hweq]
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
      (f := e) (t := Finset.univ) (fun _ _ => mem_univ _)
    simpa using h.symm
  have hdvd : m ∣ cycleLcm S := by
    rw [cycleLcm]
    have hmem : m ∈ (range ((nodes S).card + 1)).filter (IsCycleLength S) :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),
        hm_pos, fun i => Fin.init (e i : Fin (k + 1) → α), hinj,
        fun i => ⟨(e i).1, (e i).2, rfl, hlink i⟩⟩
    exact Finset.dvd_lcm hmem
  have hle1 : ∀ s : S, w s ≤ 1 := by
    intro s
    rw [hweq s, Finset.card_le_one]
    intro i hi j hj
    exact he_inj ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have hbal : ∀ v : nodes S,
      ∑ s : S, (if Fin.tail (s : Fin (k + 1) → α) = v.1 then w s else 0) =
        ∑ s : S, (if Fin.init (s : Fin (k + 1) → α) = v.1 then w s else 0) := by
    intro v
    have hside : ∀ (P : S → Prop) [DecidablePred P],
        ∑ s : S, (if P s then w s else 0) = (Finset.univ.filter fun i : Fin m => P (e i)).card := by
      intro P _
      rw [← Finset.sum_filter]
      simp_rw [hweq]
      rw [Finset.card_eq_sum_card_fiberwise (f := e) (t := Finset.univ.filter P)
        (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)]
      refine Finset.sum_congr rfl fun s hs => ?_
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h.symm ▸ (mem_filter.mp hs).2, h⟩, And.right⟩
    rw [hside, hside]
    refine Finset.card_bij (fun i _ => finRotate m i) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      rw [← hlink i, hi]
    · intro i _ j _ h; exact (finRotate m).injective h
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      refine ⟨(finRotate m).symm j, ?_, (finRotate m).apply_symm_apply j⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [hlink, (finRotate m).apply_symm_apply, hj]
  exact ⟨hsum ▸ hm_pos, hsum ▸ hdvd, hle1, hbal⟩

private def faceSolutions (S : Finset (Fin (k + 1) → α)) (T : Finset S) (N : ℕ) : Set (S → ℤ) :=
  {u ∈ nonnegSolutions S N | ∀ s ∈ T, u s = 0}

private lemma faceSolutions_count_isPoly_mod (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty)
    (hS : IsStronglyConnected S) (T : Finset S) :
    ∃ P : ℕ → Polynomial ℚ, ∀ N : ℕ, 1 ≤ N →
      ((faceSolutions S T N).ncard : ℚ) = (P (N % cycleLcm S)).eval (N : ℚ) := by
  classical
  let box01 : Finset (S → ℕ) := Fintype.piFinset fun _ => range 2
  let cycFinset : Finset (S → ℕ) :=
    box01.filter fun w => IsSimpleCycleVec S w ∧ ∀ s ∈ T, w s = 0
  let r := Fintype.card cycFinset
  let eCyc : Fin r ≃ cycFinset := (Fintype.equivFin cycFinset).symm
  let v : Fin r → S → ℕ := fun i => (eCyc i).1
  have hL : 0 < cycleLcm S := pos_cycleLcm S hne hS
  have hdvd : ∀ i : Fin r, 0 < (∑ s : S, v i s) ∧ (∑ s : S, v i s) ∣ cycleLcm S := fun i => by
    have hprops := isSimpleCycleVec_props S (mem_filter.mp (eCyc i).2).2.1
    exact ⟨hprops.1, hprops.2.1⟩
  obtain ⟨P, hP⟩ := cone_count_isPoly_mod v (cycleLcm S) hL hdvd
  refine ⟨P, fun N hN => ?_⟩
  rw [← hP N hN]
  congr 1
  -- Bijection between `faceSolutions S T N` and `coneInt v Finset.univ N` via `Nat.cast`
  refine Set.ncard_congr (fun (u : S → ℤ) _ => fun s : S => (u s).toNat) ?_ ?_ ?_
  · intro u ⟨⟨hAu, hu0⟩, huT⟩
    let uN : S → ℕ := fun s => (u s).toNat
    have huN_cast : ∀ s : S, (uN s : ℤ) = u s := fun s => Int.toNat_of_nonneg (hu0 s)
    have htot : ∑ s : S, uN s = N := by
      have h1 : ∑ s : S, u s = N := by
        have h := congrFun hAu (Sum.inl ())
        simpa [constraintMatrix, Matrix.fromRows_mulVec, Matrix.mulVec, dotProduct, rhs] using h
      have h2 : ((∑ s : S, uN s : ℕ) : ℤ) = N := by
        push_cast; simp_rw [huN_cast]; exact h1
      exact_mod_cast h2
    have hbal : ∀ x : nodes S,
        ∑ s : S, (if Fin.tail (s : Fin (k + 1) → α) = x.1 then uN s else 0) =
          ∑ s : S, (if Fin.init (s : Fin (k + 1) → α) = x.1 then uN s else 0) := by
      intro x
      rw [constraintMatrix, Matrix.fromRows_mulVec] at hAu
      have h1 := congrFun hAu (Sum.inr x)
      simp only [Sum.elim_inr, Matrix.mulVec, dotProduct, incidence, Matrix.of_apply, sub_mul,
        ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, rhs, Pi.smul_apply, Pi.zero_apply,
        smul_zero] at h1
      have h2 : ((∑ s : S, (if Fin.tail (s : Fin (k + 1) → α) = x.1 then uN s else 0) : ℕ) : ℤ) =
          ((∑ s : S, (if Fin.init (s : Fin (k + 1) → α) = x.1 then uN s else 0) : ℕ) : ℤ) := by
        push_cast
        have ht : ∀ s : S, (if Fin.tail (s : Fin (k + 1) → α) = x.1 then (uN s : ℤ) else 0) =
            if Fin.tail (s : Fin (k + 1) → α) = x.1 then u s else 0 := fun s => by
          split_ifs <;> [exact huN_cast s; rfl]
        have hi : ∀ s : S, (if Fin.init (s : Fin (k + 1) → α) = x.1 then (uN s : ℤ) else 0) =
            if Fin.init (s : Fin (k + 1) → α) = x.1 then u s else 0 := fun s => by
          split_ifs <;> [exact huN_cast s; rfl]
        simp_rw [ht, hi]
        linarith
      exact_mod_cast h2
    have huNT : ∀ s ∈ T, uN s = 0 := fun s hs => by
      dsimp only [uN]
      rw [huT s hs]
      rfl
    -- Flow decomposition by strong induction on `∑ s, f s`
    have hdecomp : ∀ (M : ℕ) (f : S → ℕ), ∑ s : S, f s = M →
        (∀ x : nodes S,
          ∑ s : S, (if Fin.tail (s : Fin (k + 1) → α) = x.1 then f s else 0) =
            ∑ s : S, (if Fin.init (s : Fin (k + 1) → α) = x.1 then f s else 0)) →
        (∀ s ∈ T, f s = 0) →
        (fun s => (f s : ℚ)) ∈ coneSetQ v Finset.univ := by
      intro M
      induction M using Nat.strong_induction_on with
      | _ M ih =>
        intro f hfM hfbal hfT
        by_cases hM0 : M = 0
        · subst hM0
          have hf0 : ∀ s : S, f s = 0 := fun s => by
            have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ s)
            omega
          exact ⟨0, fun _ => le_rfl, fun _ h => absurd (mem_univ _) h, fun s => by
            simp only [hf0 s, Nat.cast_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero]⟩
        · obtain ⟨s0, _, hs0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hfM.symm ▸ hM0)
          obtain ⟨m, hm_pos, hm_le, e, hinj, hlink, hpos_e⟩ :=
            exists_simple_cycle_of_flow S f hfbal s0 (Nat.pos_of_ne_zero hs0)
          let w : S → ℕ := fun s => (Finset.univ.filter fun i : Fin m => e i = s).card
          have hw_cyc : IsSimpleCycleVec S w := ⟨m, hm_pos, hm_le, e, hinj, hlink, fun _ => rfl⟩
          have hw_props := isSimpleCycleVec_props S hw_cyc
          have hw_le_f : ∀ s : S, w s ≤ f s := by
            intro s
            by_cases h0 : w s = 0
            · omega
            · have hpos_w : 0 < w s := Nat.pos_of_ne_zero h0
              obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos_w
              have hei : e i = s := (mem_filter.mp hi).2
              have h1 := hw_props.2.2.1 s
              have h2 := hpos_e i
              rw [hei] at h2
              omega
          have hwT : ∀ s ∈ T, w s = 0 := fun s hs => by
            have := hw_le_f s; have := hfT s hs; omega
          have hw_mem : w ∈ cycFinset :=
            mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun s =>
              mem_range.mpr (by have := hw_props.2.2.1 s; omega), hw_cyc, hwT⟩
          let f' : S → ℕ := fun s => f s - w s
          have hf'sum : ∑ s : S, f' s < M := by
            have h1 : (∑ s : S, f' s) + (∑ s : S, w s) = ∑ s : S, f s := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun s _ => Nat.sub_add_cancel (hw_le_f s)
            omega
          have hf'bal : ∀ x : nodes S,
              ∑ s : S, (if Fin.tail (s : Fin (k + 1) → α) = x.1 then f' s else 0) =
                ∑ s : S, (if Fin.init (s : Fin (k + 1) → α) = x.1 then f' s else 0) := by
            intro x
            have h1 := hfbal x
            have h2 := hw_props.2.2.2 x
            have hadd_t : (∑ s : S, (if Fin.tail (s : Fin (k + 1) → α) = x.1 then f' s else 0)) +
                (∑ s : S, (if Fin.tail (s : Fin (k + 1) → α) = x.1 then w s else 0)) =
                ∑ s : S, (if Fin.tail (s : Fin (k + 1) → α) = x.1 then f s else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => ?_
              split_ifs <;> [exact Nat.sub_add_cancel (hw_le_f s); rfl]
            have hadd_i : (∑ s : S, (if Fin.init (s : Fin (k + 1) → α) = x.1 then f' s else 0)) +
                (∑ s : S, (if Fin.init (s : Fin (k + 1) → α) = x.1 then w s else 0)) =
                ∑ s : S, (if Fin.init (s : Fin (k + 1) → α) = x.1 then f s else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => ?_
              split_ifs <;> [exact Nat.sub_add_cancel (hw_le_f s); rfl]
            omega
          have hf'T : ∀ s ∈ T, f' s = 0 := fun s hs => by simp [f', hfT s hs]
          obtain ⟨c, hc0, _, hfc⟩ := ih (∑ s : S, f' s) hf'sum f' rfl hf'bal hf'T
          let idx : Fin r := eCyc.symm ⟨w, hw_mem⟩
          have hv_idx : v idx = w := by simp [v, idx]
          refine ⟨fun i => c i + if i = idx then 1 else 0,
            fun i => by dsimp only; split_ifs <;> linarith [hc0 i],
            fun _ h => absurd (mem_univ _) h, fun s => ?_⟩
          have hfs : (f s : ℚ) = (f' s : ℚ) + (w s : ℚ) := by
            have := Nat.sub_add_cancel (hw_le_f s)
            exact_mod_cast this.symm
          have hfc' : (f' s : ℚ) = ∑ i : Fin r, c i * (v i s : ℚ) := hfc s
          dsimp only
          rw [hfs, hfc', ← hv_idx]
          simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
            Finset.sum_ite_eq', mem_univ, ite_true]
    exact ⟨htot, hdecomp N uN htot hbal huNT⟩
  · intro u1 u2 hu1 hu2 heq
    funext s
    have h1 := Int.toNat_of_nonneg (hu1.1.2 s)
    have h2 := Int.toNat_of_nonneg (hu2.1.2 s)
    rw [← h1, ← h2, congrFun heq s]
  · intro uN ⟨huN_sum, c, hc0, _, huN_eq⟩
    let u : S → ℤ := fun s => (uN s : ℤ)
    refine ⟨u, ⟨⟨?_, fun s => Nat.cast_nonneg _⟩, ?_⟩, funext fun s => Int.toNat_natCast (uN s)⟩
    · rw [constraintMatrix, Matrix.fromRows_mulVec]
      funext x
      cases x with
      | inl x =>
        cases x
        simp only [Sum.elim_inl, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, rhs,
          Pi.smul_apply, smul_eq_mul, mul_one, u]
        exact_mod_cast huN_sum
      | inr x =>
        simp only [Sum.elim_inr, Matrix.mulVec, dotProduct, incidence, Matrix.of_apply, sub_mul,
          ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, rhs, Pi.smul_apply, Pi.zero_apply,
          smul_zero, u]
        have hq : (∑ s : S, if Fin.tail (s : Fin (k + 1) → α) = x.1 then (uN s : ℚ) else 0) =
            ∑ s : S, if Fin.init (s : Fin (k + 1) → α) = x.1 then (uN s : ℚ) else 0 := by
          simp_rw [huN_eq]
          have hswap : ∀ (P : S → Prop) [DecidablePred P],
              (∑ s : S, if P s then ∑ i : Fin r, c i * (v i s : ℚ) else 0) =
              ∑ i : Fin r, c i * (∑ s : S, if P s then (v i s : ℚ) else 0) := by
            intro P _
            calc (∑ s : S, if P s then ∑ i : Fin r, c i * (v i s : ℚ) else 0)
                = ∑ s : S, ∑ i : Fin r, if P s then c i * (v i s : ℚ) else 0 :=
                  Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
              _ = ∑ i : Fin r, ∑ s : S, if P s then c i * (v i s : ℚ) else 0 := Finset.sum_comm
              _ = ∑ i : Fin r, c i * (∑ s : S, if P s then (v i s : ℚ) else 0) :=
                  Finset.sum_congr rfl fun i _ => by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
          rw [hswap, hswap]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          have hbal_i := (isSimpleCycleVec_props S (mem_filter.mp (eCyc i).2).2.1).2.2.2 x
          have hcast := congrArg (Nat.cast (R := ℚ)) hbal_i
          push_cast at hcast
          simpa only [apply_ite (Nat.cast (R := ℚ)), Nat.cast_zero] using hcast
        have hz : ((∑ s : S, if Fin.tail (s : Fin (k + 1) → α) = x.1 then
              (uN s : ℤ) else 0 : ℤ) : ℚ) =
            ((∑ s : S, if Fin.init (s : Fin (k + 1) → α) = x.1 then
              (uN s : ℤ) else 0 : ℤ) : ℚ) := by
          push_cast
          simpa only [apply_ite (Int.cast (R := ℚ)), Int.cast_zero] using hq
        have hz' : (∑ s : S, if Fin.tail (s : Fin (k + 1) → α) = x.1 then (uN s : ℤ) else 0) =
            ∑ s : S, if Fin.init (s : Fin (k + 1) → α) = x.1 then (uN s : ℤ) else 0 := by
          exact_mod_cast hz
        linarith
    · intro s hs
      have h0 : (uN s : ℚ) = 0 := by
        have h := huN_eq s
        dsimp only at h
        rw [h]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hwi : v i s = 0 := (mem_filter.mp (eCyc i).2).2.2 s hs
        simp [hwi]
      have : uN s = 0 := by exact_mod_cast h0
      simp [u, this]

private lemma posSolutions_count_isPoly_mod (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty)
    (hS : IsStronglyConnected S) :
    ∃ P : ℕ → Polynomial ℚ, ∀ N : ℕ, 1 ≤ N →
      ((posSolutions S N).ncard : ℚ) = (P (N % cycleLcm S)).eval (N : ℚ) := by
  classical
  have hface : ∀ T : Finset S, ∃ P : ℕ → Polynomial ℚ, ∀ N : ℕ, 1 ≤ N →
      ((faceSolutions S T N).ncard : ℚ) = (P (N % cycleLcm S)).eval (N : ℚ) :=
    fun T => faceSolutions_count_isPoly_mod S hne hS T
  choose PT hPT using hface
  let P : ℕ → Polynomial ℚ := fun rem =>
    ∑ T : Finset S, Polynomial.C ((-1 : ℚ) ^ T.card) * PT T rem
  refine ⟨P, fun N hN => ?_⟩
  let box : Finset (S → ℤ) := Fintype.piFinset fun _ => Finset.Icc 0 (N : ℤ)
  have hsub_box : ∀ u ∈ nonnegSolutions S N, u ∈ box := fun u hu =>
    Fintype.mem_piFinset.mpr fun s => Finset.mem_Icc.mpr ⟨hu.2 s, by
      have hsum : ∑ t : S, u t = N := by
        have h := congrFun hu.1 (Sum.inl ())
        simpa [constraintMatrix, Matrix.fromRows_mulVec, Matrix.mulVec, dotProduct, rhs] using h
      calc u s ≤ ∑ t : S, u t := Finset.single_le_sum (fun t _ => hu.2 t) (mem_univ s)
        _ = N := hsum⟩
  have hpos_iff : ∀ u : S → ℤ, u ∈ posSolutions S N ↔
      u ∈ nonnegSolutions S N ∧ ¬ ∃ s : S, u s = 0 := by
    intro u
    constructor
    · rintro ⟨hA, hpos⟩
      exact ⟨⟨hA, fun s => (hpos s).le⟩, fun ⟨s, hs⟩ => by have := hpos s; omega⟩
    · rintro ⟨⟨hA, hnn⟩, hne0⟩
      refine ⟨hA, fun s => ?_⟩
      have h1 : 0 ≤ u s := hnn s
      have h2 : u s ≠ 0 := fun h => hne0 ⟨s, h⟩
      omega
  have hncard_pos : ((posSolutions S N).ncard : ℚ) =
      ∑ u ∈ box.filter (fun u => u ∈ nonnegSolutions S N),
        (1 - if ∃ s ∈ (Finset.univ : Finset S), u s = 0 then (1 : ℚ) else 0) := by
    have h1 : ((posSolutions S N).ncard : ℚ) =
        ∑ u ∈ box.filter (fun u => u ∈ nonnegSolutions S N),
          if ¬ ∃ s : S, u s = 0 then (1 : ℚ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [← Set.ncard_coe_finset]
      congr 1
      ext u
      simp only [mem_coe, mem_filter, hpos_iff]
      exact ⟨fun ⟨hnn, hne0⟩ => ⟨⟨hsub_box u hnn, hnn⟩, hne0⟩, fun ⟨⟨_, hnn⟩, hne0⟩ => ⟨hnn, hne0⟩⟩
    rw [h1]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp_all
  have hncard_face : ∀ T : Finset S, ((faceSolutions S T N).ncard : ℚ) =
      ∑ u ∈ box.filter (fun u => u ∈ nonnegSolutions S N),
        if ∀ s ∈ T, u s = 0 then (1 : ℚ) else 0 := by
    intro T
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp only [mem_coe, mem_filter, faceSolutions, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hnn, hT⟩ => ⟨⟨hsub_box u hnn, hnn⟩, hT⟩, fun ⟨⟨_, hnn⟩, hT⟩ => ⟨hnn, hT⟩⟩
  rw [hncard_pos]
  have hpoint : ∀ u : S → ℤ,
      (1 - if ∃ s ∈ (Finset.univ : Finset S), u s = 0 then (1 : ℚ) else 0) =
      ∑ T : Finset S, (-1 : ℚ) ^ T.card * (if ∀ s ∈ T, u s = 0 then (1 : ℚ) else 0) := by
    intro u
    have hinc := incExc_indicator (Finset.univ : Finset S) (fun s => u s = 0)
    have hpow_eq : (Finset.univ : Finset S).powerset = Finset.univ := by
      ext T; simp only [mem_powerset, subset_univ, mem_univ]
    rw [hpow_eq] at hinc
    have hsplit : ∑ T : Finset S, (-1 : ℚ) ^ T.card * (if ∀ s ∈ T, u s = 0 then (1 : ℚ) else 0) =
        1 + ∑ T ∈ (Finset.univ : Finset (Finset S)).filter Finset.Nonempty,
          (-1 : ℚ) ^ T.card * (if ∀ s ∈ T, u s = 0 then (1 : ℚ) else 0) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ (∅ : Finset S))]
      simp only [card_empty, pow_zero, notMem_empty, false_implies, implies_true, ite_true, mul_one]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext T
      simp only [mem_erase, mem_univ, and_true, mem_filter, true_and, Finset.nonempty_iff_ne_empty]
    have hneg : ∑ T ∈ (Finset.univ : Finset (Finset S)).filter Finset.Nonempty,
        (-1 : ℚ) ^ (T.card + 1) * (if ∀ s ∈ T, u s = 0 then (1 : ℚ) else 0) =
        -(∑ T ∈ (Finset.univ : Finset (Finset S)).filter Finset.Nonempty,
          (-1 : ℚ) ^ T.card * (if ∀ s ∈ T, u s = 0 then (1 : ℚ) else 0)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T _ => by rw [pow_succ]; ring
    have hinc' : ∑ T ∈ (Finset.univ : Finset (Finset S)).filter Finset.Nonempty,
        (-1 : ℚ) ^ (T.card + 1) * (if ∀ s ∈ T, u s = 0 then (1 : ℚ) else 0) =
        if ∃ s ∈ (Finset.univ : Finset S), u s = 0 then (1 : ℚ) else 0 := by
      convert hinc
    linarith
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  simp only [P, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.mul_sum, ← hncard_face T, hPT T N hN]

end CycleDecomp

/-! ### Section 4: Degree extraction and Theorem 3.3 -/

section DegreeExtraction

variable {α : Type*} [DecidableEq α] {k : ℕ}

private lemma poly_degree_le_of_isBigO (Q : Polynomial ℚ) (d p r : ℕ) (hp : 0 < p)
    (hO : Asymptotics.IsBigO Filter.atTop
      (fun m : ℕ => ((Q.eval ((m * p + r : ℕ) : ℚ) : ℚ) : ℝ))
      (fun m : ℕ => ((m * p + r : ℕ) : ℝ) ^ d)) :
    Q.degree ≤ d := by
  by_contra hgt
  have hne : Q ≠ 0 := by
    intro h0; subst h0; simp at hgt
  have hnat : d < Q.natDegree := by
    rw [Polynomial.degree_eq_natDegree hne] at hgt
    exact_mod_cast (not_le.mp hgt)
  obtain ⟨C, hC⟩ := hO.bound
  rw [Filter.eventually_atTop] at hC
  obtain ⟨M0, hM0⟩ := hC
  let deg := Q.natDegree
  let a : ℝ := |(Q.leadingCoeff : ℝ)|
  have ha : 0 < a := abs_pos.mpr (by exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hne)
  let B : ℝ := ∑ i ∈ range deg, |(Q.coeff i : ℝ)|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- Evaluate at `N = m * p + r` for sufficiently large `m`
  have hval : ∀ N : ℕ, 1 ≤ N →
      a * (N : ℝ) ^ deg - B * (N : ℝ) ^ (deg - 1) ≤ |((Q.eval (N : ℚ) : ℚ) : ℝ)| := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have heval : ((Q.eval (N : ℚ) : ℚ) : ℝ) =
        (Q.leadingCoeff : ℝ) * (N : ℝ) ^ deg +
          ∑ i ∈ range deg, (Q.coeff i : ℝ) * (N : ℝ) ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
      push_cast
      rw [add_comm]
      rfl
    have hrest : |∑ i ∈ range deg, (Q.coeff i : ℝ) * (N : ℝ) ^ i| ≤ B * (N : ℝ) ^ (deg - 1) := by
      calc |∑ i ∈ range deg, (Q.coeff i : ℝ) * (N : ℝ) ^ i|
          ≤ ∑ i ∈ range deg, |(Q.coeff i : ℝ) * (N : ℝ) ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ range deg, |(Q.coeff i : ℝ)| * (N : ℝ) ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul, abs_pow, abs_of_nonneg (a := (N : ℝ)) (Nat.cast_nonneg N)]
        _ ≤ ∑ i ∈ range deg, |(Q.coeff i : ℝ)| * (N : ℝ) ^ (deg - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hN1 (Nat.le_sub_one_of_lt (mem_range.mp hi))) (abs_nonneg _)
        _ = B * (N : ℝ) ^ (deg - 1) := (Finset.sum_mul _ _ _).symm
    have htri : a * (N : ℝ) ^ deg - |∑ i ∈ range deg, (Q.coeff i : ℝ) * (N : ℝ) ^ i| ≤
        |((Q.eval (N : ℚ) : ℚ) : ℝ)| := by
      rw [heval]
      have h1 := abs_sub_abs_le_abs_add ((Q.leadingCoeff : ℝ) * (N : ℝ) ^ deg)
        (∑ i ∈ range deg, (Q.coeff i : ℝ) * (N : ℝ) ^ i)
      rw [abs_mul, abs_pow, abs_of_nonneg (a := (N : ℝ)) (Nat.cast_nonneg N)] at h1
      linarith
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max (M0 : ℝ) 1) ((B + max C 0 + 1) / a))
  have hm_M0 : M0 ≤ m := by
    have : (M0 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hm
    exact_mod_cast this.le
  let N := m * p + r
  have hN_ge_m : m ≤ N := by
    have : m * 1 ≤ m * p := Nat.mul_le_mul_left m hp
    omega
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hm
    have hm1 : 1 ≤ m := by exact_mod_cast this.le
    omega
  have hN_gt : (B + max C 0 + 1) / a < (N : ℝ) := by
    have h1 : (B + max C 0 + 1) / a < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
    have h2 : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_m
    linarith
  have hupper := hM0 m hm_M0
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg N) d)] at hupper
  have hlower := hval N hN1
  have hpow_le : (N : ℝ) ^ d ≤ (N : ℝ) ^ (deg - 1) :=
    pow_le_pow_right₀ (by exact_mod_cast hN1) (by omega)
  have hpow_deg : (N : ℝ) ^ deg = (N : ℝ) * (N : ℝ) ^ (deg - 1) := by
    have h1 : deg = (deg - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ']
  have hC_le : C * (N : ℝ) ^ d ≤ max C 0 * (N : ℝ) ^ (deg - 1) := by
    calc C * (N : ℝ) ^ d ≤ max C 0 * (N : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (Nat.cast_nonneg N) d)
      _ ≤ max C 0 * (N : ℝ) ^ (deg - 1) :=
          mul_le_mul_of_nonneg_left hpow_le (le_max_right C 0)
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ (deg - 1) := pow_pos (by exact_mod_cast hN1) _
  have h1 : a * (N : ℝ) * (N : ℝ) ^ (deg - 1) ≤ (B + max C 0) * (N : ℝ) ^ (deg - 1) := by
    have hlow' : a * ((N : ℝ) * (N : ℝ) ^ (deg - 1)) - B * (N : ℝ) ^ (deg - 1) ≤
        |((Q.eval (N : ℚ) : ℚ) : ℝ)| := by rwa [← hpow_deg]
    linarith
  have h2 : a * (N : ℝ) ≤ B + max C 0 := le_of_mul_le_mul_right (by linarith) hpow_pos
  have h3 : B + max C 0 + 1 < a * (N : ℝ) := by
    have := (div_lt_iff₀ ha).mp hN_gt
    linarith
  linarith

private lemma poly_degree_ge_of_lower (Q : Polynomial ℚ) (d p L r : ℕ) (hp : 0 < p) (hL : 0 < L)
    (c : ℝ) (hc : 0 < c)
    (hlow : ∀ᶠ m : ℕ in Filter.atTop,
      c * ((m * (L * p) + r : ℕ) : ℝ) ^ d ≤ ((Q.eval ((m * (L * p) + r : ℕ) : ℚ) : ℚ) : ℝ)) :
    (d : WithBot ℕ) ≤ Q.degree := by
  by_contra hlt
  have hQ_ne : Q ≠ 0 := by
    intro h0
    subst h0
    rw [Filter.eventually_atTop] at hlow
    obtain ⟨M0, hM0⟩ := hlow
    have h1 := hM0 (M0 + 1) (Nat.le_succ M0)
    simp only [Polynomial.eval_zero, Rat.cast_zero] at h1
    have hN : (0 : ℝ) < ((M0 + 1) * (L * p) + r : ℕ) := by
      exact_mod_cast (by have := Nat.mul_pos hL hp; nlinarith : 0 < (M0 + 1) * (L * p) + r)
    have hpos : 0 < c * (((M0 + 1) * (L * p) + r : ℕ) : ℝ) ^ d := mul_pos hc (pow_pos hN d)
    linarith
  have hdeg_lt : Q.natDegree < d := by
    rw [Polynomial.degree_eq_natDegree hQ_ne] at hlt
    exact_mod_cast (not_le.mp hlt)
  rw [Filter.eventually_atTop] at hlow
  obtain ⟨M0, hM0⟩ := hlow
  let B : ℝ := ∑ i ∈ range (Q.natDegree + 1), |(Q.coeff i : ℝ)|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max (M0 : ℝ) 1) ((B + 1) / c))
  have hm_M0 : M0 ≤ m := by
    have : (M0 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hm
    exact_mod_cast this.le
  let N := m * (L * p) + r
  have hLp : 0 < L * p := Nat.mul_pos hL hp
  have hN_ge_m : m ≤ N := by
    have : m * 1 ≤ m * (L * p) := Nat.mul_le_mul_left m hLp
    omega
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hm
    have hm1 : 1 ≤ m := by exact_mod_cast this.le
    omega
  have hN_gt : (B + 1) / c < (N : ℝ) := by
    have h1 : (B + 1) / c < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
    have h2 : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_m
    linarith
  have hlow_m := hM0 m hm_M0
  have hQ_upper : ((Q.eval (N : ℚ) : ℚ) : ℝ) ≤ B * (N : ℝ) ^ Q.natDegree := by
    calc ((Q.eval (N : ℚ) : ℚ) : ℝ)
        ≤ |((Q.eval (N : ℚ) : ℚ) : ℝ)| := le_abs_self _
      _ = |∑ i ∈ range (Q.natDegree + 1), (Q.coeff i : ℝ) * (N : ℝ) ^ i| := by
          rw [Polynomial.eval_eq_sum_range]; push_cast; rfl
      _ ≤ ∑ i ∈ range (Q.natDegree + 1), |(Q.coeff i : ℝ) * (N : ℝ) ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ range (Q.natDegree + 1), |(Q.coeff i : ℝ)| * (N : ℝ) ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_pow, abs_of_nonneg (a := (N : ℝ)) (Nat.cast_nonneg N)]
      _ ≤ ∑ i ∈ range (Q.natDegree + 1), |(Q.coeff i : ℝ)| * (N : ℝ) ^ Q.natDegree := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by exact_mod_cast hN1) (Nat.lt_succ_iff.mp (mem_range.mp hi)))
            (abs_nonneg _)
      _ = B * (N : ℝ) ^ Q.natDegree := (Finset.sum_mul _ _ _).symm
  have hpow_le : (N : ℝ) ^ Q.natDegree * (N : ℝ) ≤ (N : ℝ) ^ d := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by exact_mod_cast hN1) hdeg_lt
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ Q.natDegree := pow_pos (by exact_mod_cast hN1) _
  have h1 : c * (N : ℝ) * (N : ℝ) ^ Q.natDegree ≤ B * (N : ℝ) ^ Q.natDegree := by
    have : c * ((N : ℝ) ^ Q.natDegree * (N : ℝ)) ≤ c * (N : ℝ) ^ d :=
      mul_le_mul_of_nonneg_left hpow_le hc.le
    linarith
  have h2 : c * (N : ℝ) ≤ B := le_of_mul_le_mul_right (by linarith) hpow_pos
  have h3 : B + 1 < c * (N : ℝ) := by
    have := (div_lt_iff₀ hc).mp hN_gt
    linarith
  linarith

private lemma nonnegSolutions_coord_le' (S : Finset (Fin (k + 1) → α)) (N : ℕ) {u : S → ℤ}
    (hu : u ∈ nonnegSolutions S N) (s : S) : u s ≤ N := by
  have hsum : ∑ t : S, u t = N := by
    have h := congrFun hu.1 (Sum.inl ())
    simpa [constraintMatrix, Matrix.fromRows_mulVec, Matrix.mulVec, dotProduct, rhs] using h
  calc u s ≤ ∑ t : S, u t := Finset.single_le_sum (fun t _ => hu.2 t) (mem_univ s)
    _ = N := hsum

private lemma nonnegSolutions_finite' (S : Finset (Fin (k + 1) → α)) (N : ℕ) :
    (nonnegSolutions S N).Finite := by
  let box : Finset (S → ℤ) := Fintype.piFinset fun _ => Finset.Icc 0 (N : ℤ)
  refine box.finite_toSet.subset fun u hu => Fintype.mem_piFinset.mpr fun s =>
    Finset.mem_Icc.mpr ⟨hu.2 s, nonnegSolutions_coord_le' S N hu s⟩

private lemma pathFlow' (S : Finset (Fin (k + 1) → α)) {a b : Fin k → α}
    (hpath : Relation.ReflTransGen (Arc S) a b) :
    ∃ u : S → ℤ, 0 ≤ u ∧ ∀ v : nodes S,
      (incidence S).mulVec u v =
        (if b = v then 1 else 0) - (if a = v then 1 else 0) := by
  induction hpath with
  | refl => exact ⟨0, le_rfl, by simp⟩
  | @tail b c _ harc ih =>
    obtain ⟨u, hu, hbal⟩ := ih
    obtain ⟨s, hs, hsrc, htgt⟩ := harc
    refine ⟨u + Pi.single ⟨s, hs⟩ 1, fun t => ?_, fun v => ?_⟩
    · change 0 ≤ u t + (Pi.single ⟨s, hs⟩ 1 : S → ℤ) t
      have hn : 0 ≤ (Pi.single ⟨s, hs⟩ 1 : S → ℤ) t := by
        simp only [Pi.single_apply]; split <;> norm_num
      exact add_nonneg (hu t) hn
    · rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single_one, hbal v]
      simp only [Matrix.col_apply, incidence, Matrix.of_apply, hsrc, htgt]
      ring

private lemma posSolutions_nonempty' (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty)
    (hS : IsStronglyConnected S) : ∃ L : ℕ, 0 < L ∧ (posSolutions S L).Nonempty := by
  have hflow : ∀ s : S, ∃ u : S → ℤ, 0 ≤ u ∧ 0 < u s ∧ (incidence S).mulVec u = 0 := by
    intro s
    have hpre : Fin.init (s : Fin (k + 1) → α) ∈ nodes S :=
      mem_union_left _ (mem_image_of_mem _ s.2)
    have hpost : Fin.tail (s : Fin (k + 1) → α) ∈ nodes S :=
      mem_union_right _ (mem_image_of_mem _ s.2)
    obtain ⟨u, hu, hbal⟩ := pathFlow' S (hS _ hpost _ hpre)
    refine ⟨u + Pi.single s 1, fun t => ?_, ?_, ?_⟩
    · change 0 ≤ u t + (Pi.single s 1 : S → ℤ) t
      have hn : 0 ≤ (Pi.single s 1 : S → ℤ) t := by
        simp only [Pi.single_apply]; split <;> norm_num
      exact add_nonneg (hu t) hn
    · have hn : (0 : ℤ) ≤ u s := hu s
      simpa using (by omega : 0 < u s + 1)
    · funext v
      rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single_one, hbal v]
      simp only [Matrix.col_apply, incidence, Matrix.of_apply, Pi.zero_apply]
      ring
  choose u hu hpos hbal using hflow
  let w : S → ℤ := ∑ s : S, u s
  have hw : ∀ s, 0 < w s := fun s => by
    have hle : u s s ≤ ∑ t : S, u t s :=
      Finset.single_le_sum (fun t _ => hu t s) (mem_univ s)
    simpa [w, Finset.sum_apply] using (hpos s).trans_le hle
  have hbalance : (incidence S).mulVec w = 0 := by simp [w, Matrix.mulVec_sum, hbal]
  have htot : 0 < ∑ s : S, w s := by
    obtain ⟨s, hs⟩ := hne
    exact Finset.sum_pos (fun s _ => hw s) ⟨⟨s, hs⟩, mem_univ _⟩
  refine ⟨(∑ s : S, w s).toNat, by omega, w, ?_, hw⟩
  ext i
  cases i with
  | inl i => simpa [constraintMatrix, Matrix.mulVec, dotProduct, rhs] using le_of_lt htot
  | inr v => simpa [constraintMatrix, Matrix.fromRows_mulVec, rhs] using congrFun hbalance v

private lemma constraintMatrix_rank_eq_nodes' (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty)
    (hS : IsStronglyConnected S) :
    ((constraintMatrix S).map (Int.castRingHom ℚ)).rank = (nodes S).card := by
  classical
  let A := (constraintMatrix S).map (Int.castRingHom ℚ)
  have hge : (nodes S).card ≤ A.rank := by
    obtain ⟨s, hs⟩ := hne
    let z : nodes S := ⟨Fin.init s, mem_union_left _ (mem_image_of_mem _ hs)⟩
    let R := Unit ⊕ {v : nodes S // v ≠ z}
    let row : R → Unit ⊕ nodes S := Sum.map id Subtype.val
    let M : Matrix R S ℚ := A.submatrix row id
    let top : R := Sum.inl ()
    obtain ⟨L, hL, u, hu⟩ := posSolutions_nonempty' S ⟨s, hs⟩ hS
    let uq : S → ℚ := fun t => u t
    have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
    have hglobal : M.mulVec uq = (L : ℚ) • Pi.single top 1 := by
      ext r
      change A.mulVec ((Int.castRingHom ℚ) ∘ u) (row r) = _
      rw [← (Int.castRingHom ℚ).map_mulVec (constraintMatrix S) u, hu.1]
      cases r with
      | inl r => cases r; simp [rhs, row, top]
      | inr r => simp [rhs, row, top]
    have hsingle : ∀ r : R, ∃ x : S → ℚ, M.mulVec x = Pi.single r 1 := by
      intro r
      cases r with
      | inl r =>
        cases r
        refine ⟨(L : ℚ)⁻¹ • uq, ?_⟩
        rw [Matrix.mulVec_smul, hglobal, smul_smul, inv_mul_cancel₀ hLq, one_smul]
      | inr v =>
        obtain ⟨q, _, hbal⟩ := pathFlow' S (hS z z.2 v.1 v.1.2)
        let qq : S → ℚ := fun t => q t
        let T : ℚ := (∑ t : S, q t : ℤ)
        have hp : M.mulVec qq = T • Pi.single top 1 + Pi.single (Sum.inr v) 1 := by
          ext r
          change A.mulVec ((Int.castRingHom ℚ) ∘ q) (row r) = _
          rw [← (Int.castRingHom ℚ).map_mulVec (constraintMatrix S) q]
          cases r with
          | inl r =>
            cases r
            simp [constraintMatrix, Matrix.mulVec, dotProduct, T, row, top]
          | inr w =>
            have hz : (z : Fin k → α) ≠ (w.1 : Fin k → α) :=
              fun h => w.2 (Subtype.ext h.symm)
            have hvw : (v.1 : Fin k → α) = (w.1 : Fin k → α) ↔ v = w := by
              simp only [Subtype.ext_iff]
            change (((incidence S).mulVec q w.1 : ℤ) : ℚ) = _
            rw [hbal]
            simp [Pi.single_apply, top, hz, hvw, eq_comm]
        refine ⟨qq - (T / (L : ℚ)) • uq, ?_⟩
        rw [Matrix.mulVec_sub, hp, Matrix.mulVec_smul, hglobal, smul_smul,
          div_mul_cancel₀ T hLq, add_sub_cancel_left]
    choose g hg using hsingle
    have hsurj : Function.Surjective M.mulVecLin := fun x =>
      ⟨∑ r : R, x r • g r, by
        change M.mulVec (∑ r : R, x r • g r) = x
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hg]
        ext r; simp [Finset.sum_apply, Pi.single_apply]⟩
    have hcard : Fintype.card R = (nodes S).card := by
      have hz : 0 < (nodes S).card := Finset.card_pos.mpr ⟨z, z.2⟩
      have hsub : Fintype.card {v : nodes S // v ≠ z} = (nodes S).card - 1 := by
        rw [Fintype.card_subtype_compl (fun v : nodes S => v = z)]; simp
      simp only [R, Fintype.card_sum, Fintype.card_unit, hsub]; omega
    have hrank : M.rank = (nodes S).card := by
      rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, hcard]
    exact hrank.symm.trans_le (Matrix.rank_submatrix_le A row id)
  have hcol : ∀ s : S, ∑ v : nodes S, A.row (Sum.inr v) s = 0 := by
    intro s
    have key (z : nodes S) :
        (∑ v : nodes S, if (z : Fin k → α) = v then (1 : ℤ) else 0) = 1 := by
      simp only [← Subtype.ext_iff]; simp
    let p : nodes S := ⟨Fin.init s.1, mem_union_left _ (mem_image_of_mem _ s.2)⟩
    let t : nodes S := ⟨Fin.tail s.1, mem_union_right _ (mem_image_of_mem _ s.2)⟩
    have hi : ∑ v : nodes S, incidence S v s = 0 := by
      change (∑ v : nodes S, ((if (t : Fin k → α) = v then (1 : ℤ) else 0) -
        (if (p : Fin k → α) = v then 1 else 0))) = 0
      rw [Finset.sum_sub_distrib, key, key, sub_self]
    simpa [A, constraintMatrix, Matrix.row_apply] using congrArg (Int.castRingHom ℚ) hi
  let c : Unit ⊕ nodes S → ℚ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hsum : ∑ r, c r • A.row r = 0 := by
    ext s; simpa [c, Fintype.sum_sum_type, Finset.sum_apply] using hcol s
  have hnot : ¬ LinearIndependent ℚ A.row := by
    intro hli
    obtain ⟨s, hs⟩ := hne
    let z : nodes S := ⟨Fin.init s, mem_union_left _ (mem_image_of_mem _ hs)⟩
    have hc := Fintype.linearIndependent_iff.mp hli c hsum (Sum.inr z)
    norm_num [c] at hc
  have hneq : A.rank ≠ Fintype.card (Unit ⊕ nodes S) := by
    intro h
    apply hnot
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Unit ⊕ nodes S) = Module.finrank ℚ (Submodule.span ℚ (Set.range A.row))
    rw [← Matrix.rank_eq_finrank_span_row, h]
  have hbound := Matrix.rank_le_card_height A
  have hcard : Fintype.card (Unit ⊕ nodes S) = (nodes S).card + 1 := by simp [Nat.add_comm]
  change A.rank = (nodes S).card
  omega

private lemma nonnegSolutions_isBigO' (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty)
    (hS : IsStronglyConnected S) :
    Asymptotics.IsBigO Filter.atTop
      (fun n => ((nonnegSolutions S (n - k)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card)) := by
  classical
  let A := (constraintMatrix S).map (Int.castRingHom ℚ)
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ A.col
  let : Fintype κ := Fintype.ofInjective a ha
  let B : Finset S := Finset.univ.image a
  have hBcard : B.card = A.rank := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ,
      Matrix.rank_eq_finrank_span_cols, ← hspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  let J : Finset S := Bᶜ
  have hJcard : J.card = S.card - (nodes S).card := by
    rw [Finset.card_compl, Fintype.card_coe, hBcard, constraintMatrix_rank_eq_nodes' S hne hS]
  have hinj : ∀ N, Set.InjOn (fun u : S → ℤ => fun t : J => u t) (nonnegSolutions S N) := by
    intro N u hu v hv huv
    have hA : A.mulVec ((Int.castRingHom ℚ) ∘ u) = A.mulVec ((Int.castRingHom ℚ) ∘ v) := by
      ext r
      rw [← (Int.castRingHom ℚ).map_mulVec (constraintMatrix S) u,
        ← (Int.castRingHom ℚ).map_mulVec (constraintMatrix S) v, hu.1, hv.1]
    have hzero : ∑ i : S, ((u i : ℚ) - (v i : ℚ)) • A.col i = 0 := by
      have hv' : A.mulVec (((Int.castRingHom ℚ) ∘ u) - ((Int.castRingHom ℚ) ∘ v)) = 0 := by
        rw [Matrix.mulVec_sub, hA, sub_self]
      ext r
      simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using congrFun hv' r
    have hJ : ∀ j ∈ J, (u j : ℚ) = (v j : ℚ) := fun j hj =>
      congrArg (Int.castRingHom ℚ) (congrFun huv ⟨j, hj⟩)
    have hsel : ∑ j : κ, ((u (a j) : ℚ) - (v (a j) : ℚ)) • A.col (a j) = 0 := by
      rw [← hzero]
      apply Fintype.sum_of_injective a ha
      · intro i hi
        have hiB : i ∉ B := by simpa [B] using hi
        simp [hJ i (Finset.mem_compl.mpr hiB)]
      · intro _; rfl
    have hc : ∀ j : κ, (u (a j) : ℚ) = (v (a j) : ℚ) := fun j =>
      sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hsel j)
    funext i
    by_cases hi : i ∈ B
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact_mod_cast hc j
    · exact_mod_cast hJ i (Finset.mem_compl.mpr hi)
  apply Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ J.card)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_natCast, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  have hncard_le : (nonnegSolutions S (n - k)).ncard ≤ (n - k + 1) ^ J.card := by
    let box : Finset (J → ℤ) := Fintype.piFinset fun _ => Finset.Icc 0 ((n - k : ℕ) : ℤ)
    have hf : ∀ u ∈ nonnegSolutions S (n - k),
        (fun t : J => u t) ∈ (box : Set (J → ℤ)) := fun u hu =>
      Fintype.mem_piFinset.mpr fun t =>
        Finset.mem_Icc.mpr ⟨hu.2 t, nonnegSolutions_coord_le' S (n - k) hu t⟩
    have hbox : box.card = (n - k + 1) ^ J.card := by
      rw [Fintype.card_piFinset]
      simp only [Int.card_Icc, sub_zero, Finset.prod_const]
      congr 1; rw [Finset.card_univ, Fintype.card_coe]
    simpa only [Set.ncard_coe_finset, hbox] using
      Set.ncard_le_ncard_of_injOn _ hf (hinj (n - k)) box.finite_toSet
  calc ((nonnegSolutions S (n - k)).ncard : ℝ)
      ≤ ((n - k + 1 : ℕ) : ℝ) ^ J.card := by exact_mod_cast hncard_le
    _ ≤ (2 * (n : ℝ)) ^ J.card := by
        apply pow_le_pow_left₀ (Nat.cast_nonneg _)
        exact_mod_cast (by omega : n - k + 1 ≤ 2 * n)
    _ = (2 : ℝ) ^ J.card * (n : ℝ) ^ (S.card - (nodes S).card) := by
        rw [mul_pow, hJcard]

private lemma posSolutions_lower_bound' (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty)
    (hS : IsStronglyConnected S) :
    ∃ L : ℕ, 0 < L ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop,
      L ∣ n - (k + 1) + 1 →
        c * (n : ℝ) ^ (S.card - (nodes S).card) ≤ (posSolutions S (n - k)).ncard := by
  classical
  let A := (constraintMatrix S).map (Int.castRingHom ℚ)
  let d := S.card - (nodes S).card
  have hdim : Module.finrank ℚ A.mulVecLin.ker = d := by
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    have hr : Module.finrank ℚ A.mulVecLin.range = (nodes S).card :=
      constraintMatrix_rank_eq_nodes' S hne hS
    rw [hr, Module.finrank_pi, Fintype.card_coe] at h
    omega
  let b := (Module.finBasis ℚ A.mulVecLin.ker).reindex (finCongr hdim)
  have hli : LinearIndependent ℚ (fun i => (b i).1) :=
    b.linearIndependent.map_injOn (Submodule.subtype _) Subtype.val_injective.injOn
  obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun p : Fin d × S => (b p.1).1 p.2)
  choose v hv using ht
  let w : Fin d → S → ℤ := fun i s => v (i, s)
  have ht0 : (t : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp t.2
  have htq : ((t : ℤ) : ℚ) ≠ 0 := by exact_mod_cast ht0
  have hli_w : LinearIndependent ℚ (fun i s => (w i s : ℚ)) := by
    have h := hli.units_smul (fun _ => Units.mk0 ((t : ℤ) : ℚ) htq)
    convert h using 1
    funext i s; exact hv (i, s)
  have hw_ker : ∀ i, (constraintMatrix S).mulVec (w i) = 0 := fun i => by
    have hzero : A.mulVec (fun s => (w i s : ℚ)) = 0 := by
      have h1 : (fun s => (w i s : ℚ)) = ((t : ℤ) : ℚ) • (b i).1 := funext fun s => hv (i, s)
      rw [h1, Matrix.mulVec_smul]
      have hb : A.mulVec (b i).1 = 0 := (b i).2
      rw [hb, smul_zero]
    ext s
    have hs := congrFun hzero s
    change A.mulVec ((Int.castRingHom ℚ) ∘ w i) s = 0 at hs
    rw [← (Int.castRingHom ℚ).map_mulVec] at hs
    have hs' : (((constraintMatrix S).mulVec (w i) s : ℤ) : ℚ) = 0 := hs
    change (constraintMatrix S).mulVec (w i) s = 0
    exact_mod_cast hs'
  obtain ⟨L0, hL0, u, hu⟩ := posSolutions_nonempty' S hne hS
  let C : ℕ := 1 + ∑ i : Fin d, ∑ s : S, (w i s).natAbs
  have hC : 0 < C := by simp [C]
  let L := C * L0
  have hL : 0 < L := Nat.mul_pos hC hL0
  have hcount : ∀ M : ℕ, 0 < M → (M + 1) ^ d ≤ (posSolutions S (L * M)).ncard := by
    intro M hM
    let box : Finset (Fin d → ℕ) := Fintype.piFinset fun _ => Finset.Icc 0 M
    let f : (Fin d → ℕ) → (S → ℤ) := fun a =>
      ((C * M : ℕ) : ℤ) • u + ∑ i : Fin d, (a i : ℤ) • w i
    have hf : ∀ a ∈ (box : Set (Fin d → ℕ)), f a ∈ posSolutions S (L * M) := by
      intro a ha
      have haM : ∀ i, a i ≤ M := fun i =>
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ha i)).2
      refine ⟨?_, fun s => ?_⟩
      · change (constraintMatrix S).mulVec
          (((C * M : ℕ) : ℤ) • u + ∑ i : Fin d, (a i : ℤ) • w i) = _
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum]
        simp only [Matrix.mulVec_smul, hw_ker, smul_zero, Finset.sum_const_zero, add_zero,
          hu.1, smul_smul, L]
        congr 1; push_cast; ring
      · have hsumabs : ∑ i : Fin d, (w i s).natAbs ≤ C - 1 := by
          change (∑ i : Fin d, (w i s).natAbs) ≤
            (1 + ∑ i : Fin d, ∑ t : S, (w i t).natAbs) - 1
          rw [Nat.add_sub_cancel_left]
          exact Finset.sum_le_sum fun i _ =>
            Finset.single_le_sum (fun t _ => Nat.zero_le (w i t).natAbs) (mem_univ s)
        have hterm : ∀ i : Fin d, -(M : ℤ) * (w i s).natAbs ≤ (a i : ℤ) * w i s := by
          intro i
          have hai : (a i : ℤ) ≤ M := by exact_mod_cast haM i
          have hlo : -((w i s).natAbs : ℤ) ≤ w i s := by simpa using neg_abs_le (w i s)
          have h1 := mul_nonneg (Nat.cast_nonneg (a i)) (by omega : 0 ≤ w i s + (w i s).natAbs)
          have h2 := mul_nonneg (by omega : 0 ≤ (M : ℤ) - a i)
            (Nat.cast_nonneg (w i s).natAbs : (0 : ℤ) ≤ (w i s).natAbs)
          nlinarith
        have hsum : -(M : ℤ) * ∑ i : Fin d, ((w i s).natAbs : ℤ) ≤
            ∑ i : Fin d, (a i : ℤ) * w i s := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hterm i
        have hsumabs' : (∑ i : Fin d, ((w i s).natAbs : ℤ)) ≤ (C : ℤ) - 1 := by
          have hc : C - 1 + 1 = C := by omega
          have hh : (∑ i : Fin d, ((w i s).natAbs : ℤ)) ≤ ((C - 1 : ℕ) : ℤ) := by
            exact_mod_cast hsumabs
          have hcc : ((C - 1 : ℕ) : ℤ) + 1 = C := by exact_mod_cast hc
          omega
        have hus : (1 : ℤ) ≤ u s := by have := hu.2 s; omega
        have hm : (0 : ℤ) < M := by exact_mod_cast hM
        have h1 := mul_nonneg (Nat.cast_nonneg (C * M) : (0 : ℤ) ≤ ((C * M : ℕ) : ℤ))
          (sub_nonneg.mpr hus)
        have h2 := mul_nonneg (Nat.cast_nonneg M : (0 : ℤ) ≤ M) (sub_nonneg.mpr hsumabs')
        change 0 < ((C * M : ℕ) : ℤ) * u s + (∑ i : Fin d, (a i : ℤ) • w i) s
        rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]; push_cast at h1 ⊢; nlinarith
    have hinj : Function.Injective f := fun a b hab => by
      have hsum : (∑ i : Fin d, (a i : ℤ) • w i) = ∑ i : Fin d, (b i : ℤ) • w i :=
        add_left_cancel hab
      have hsumq : (∑ i : Fin d, (a i : ℚ) • (fun s => (w i s : ℚ))) =
          ∑ i : Fin d, (b i : ℚ) • (fun s => (w i s : ℚ)) := by
        ext s; have hh := congrFun hsum s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hh ⊢; exact_mod_cast hh
      funext i
      exact_mod_cast congrFun (hli_w.fintypeLinearCombination_injective hsumq) i
    have hfin : (posSolutions S (L * M)).Finite :=
      (nonnegSolutions_finite' S _).subset fun x hx => ⟨hx.1, fun s => (hx.2 s).le⟩
    have hcard : box.card = (M + 1) ^ d := by rw [Fintype.card_piFinset]; simp
    simpa only [Set.ncard_coe_finset, hcard] using
      Set.ncard_le_ncard_of_injOn f hf hinj.injOn hfin
  have hden : (0 : ℝ) < 2 * (L : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hL)
  refine ⟨L, hL, (1 / (2 * (L : ℝ))) ^ d, pow_pos (one_div_pos.mpr hden) _, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max (k + 1) (2 * k))] with n hn hdiv
  have hnk : k + 1 ≤ n := (le_max_left _ _).trans hn
  have hnk2 : 2 * k ≤ n := (le_max_right _ _).trans hn
  rw [show n - (k + 1) + 1 = n - k by omega] at hdiv
  obtain ⟨M, hM⟩ := hdiv
  have hm : 0 < M := by
    by_contra h0; have : M = 0 := by omega
    simp [this] at hM; omega
  have hratio : (n : ℝ) / (2 * (L : ℝ)) ≤ M := by
    apply (div_le_iff₀ hden).mpr
    have hh : (n : ℝ) ≤ 2 * ((L : ℝ) * M) := by exact_mod_cast (by omega : n ≤ 2 * (L * M))
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hh
  have hbase : 1 / (2 * (L : ℝ)) * (n : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
    have hh := hratio.trans (Nat.cast_le.mpr (Nat.le_succ M) : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ))
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hh
  have hcounts : (((M + 1 : ℕ) : ℝ) ^ d) ≤ (posSolutions S (n - k)).ncard := by
    have hh := hcount M hm; rw [← hM] at hh; exact_mod_cast hh
  calc (1 / (2 * (L : ℝ))) ^ d * (n : ℝ) ^ d
      = (1 / (2 * (L : ℝ)) * (n : ℝ)) ^ d := (mul_pow _ _ _).symm
    _ ≤ (((M + 1 : ℕ) : ℝ) ^ d) :=
        pow_le_pow_left₀ (mul_nonneg (one_div_nonneg.mpr hden.le) (Nat.cast_nonneg _)) hbase d
    _ ≤ (posSolutions S (n - k)).ncard := hcounts

private lemma isQuasiPolynomial_of_poly_mod_bounds (f : ℕ → ℕ) (d p k : ℕ) (hp : 0 < p)
    (P : ℕ → Polynomial ℚ)
    (hP : ∀ N : ℕ, 1 ≤ N → (f N : ℚ) = (P (N % p)).eval (N : ℚ))
    (hO : Asymptotics.IsBigO Filter.atTop (fun n => (f (n - k) : ℝ)) (fun n => (n : ℝ) ^ d))
    (hlow : ∃ L : ℕ, 0 < L ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop,
      L ∣ n - (k + 1) + 1 → c * (n : ℝ) ^ d ≤ (f (n - k) : ℝ)) :
    IsQuasiPolynomial (fun n => (f (n - k) : ℚ)) d p (k + 2) := by
  let Q : ℕ → Polynomial ℚ := fun r =>
    (P ((r + p - k % p) % p)).comp (Polynomial.X - Polynomial.C (k : ℚ))
  have hQ_eq : ∀ n : ℕ, k + 2 ≤ n → (f (n - k) : ℚ) = (Q (n % p)).eval (n : ℚ) := by
    intro n hn
    have hnk1 : 1 ≤ n - k := by omega
    rw [hP (n - k) hnk1]
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hcast : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub (by omega)
    rw [hcast]
    congr 2
    have hmod : (n - k) % p = (n % p + p - k % p) % p := by
      have hk1 : k % p < p := Nat.mod_lt k hp
      have h1 : ((n - k) + k) % p = n % p := by rw [Nat.sub_add_cancel (by omega)]
      have h2 : ((n - k) % p + k % p) % p = n % p := by rw [Nat.mod_add_mod, Nat.add_mod_mod, h1]
      have h3 : (n - k) % p < p := Nat.mod_lt _ hp
      by_cases hle : k % p ≤ n % p
      · have : (n - k) % p + k % p = n % p := by
          by_contra hne
          have hlt : (n - k) % p + k % p < 2 * p := by omega
          by_cases hge : p ≤ (n - k) % p + k % p
          · have := Nat.mod_eq_sub_mod hge
            rw [Nat.mod_eq_of_lt (by omega : (n - k) % p + k % p - p < p)] at this
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h2
            omega
        have : n % p + p - k % p = (n - k) % p + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h3]
      · have : (n - k) % p + k % p = n % p + p := by
          have hge : p ≤ (n - k) % p + k % p := by
            by_contra hlt
            rw [Nat.mod_eq_of_lt (by omega)] at h2
            omega
          have := Nat.mod_eq_sub_mod hge
          rw [Nat.mod_eq_of_lt (by omega : (n - k) % p + k % p - p < p)] at this
          omega
        have : n % p + p - k % p = (n - k) % p := by omega
        rw [this, Nat.mod_eq_of_lt h3]
    rw [hmod]
  have hdeg_le : ∀ r < p, (Q r).degree ≤ d := by
    intro r hr
    refine poly_degree_le_of_isBigO (Q r) d p r hp ?_
    have hO_comp : Asymptotics.IsBigO Filter.atTop
        (fun m : ℕ => (f (m * p + r - k) : ℝ))
        (fun m : ℕ => ((m * p + r : ℕ) : ℝ) ^ d) := by
      have htend : Filter.Tendsto (fun m : ℕ => m * p + r) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun m => by
          change m ≤ m * p + r
          have : m ≤ m * p := Nat.le_mul_of_pos_right m hp; omega) Filter.tendsto_id
      exact hO.comp_tendsto htend
    refine hO_comp.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop (k + 2)] with m hm
    have hmp : k + 2 ≤ m * p + r := by
      have : m ≤ m * p := Nat.le_mul_of_pos_right m hp; omega
    have hmod : (m * p + r) % p = r := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
    have heq := hQ_eq (m * p + r) hmp
    rw [hmod] at heq
    have := congrArg (Rat.cast (K := ℝ)) heq
    simpa using this
  obtain ⟨L, hL, c, hc, hlow_ev⟩ := hlow
  have hdeg_eq : ∃ r < p, (Q r).degree = d := by
    let r0 := k % p
    have hr0 : r0 < p := Nat.mod_lt k hp
    refine ⟨r0, hr0, le_antisymm (hdeg_le r0 hr0) ?_⟩
    have hlow_m : ∀ᶠ m : ℕ in Filter.atTop,
        c * ((m * (L * p) + k : ℕ) : ℝ) ^ d ≤
          (((Q r0).eval ((m * (L * p) + k : ℕ) : ℚ) : ℚ) : ℝ) := by
      have htend : Filter.Tendsto (fun m : ℕ => m * (L * p) + k) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun m => by
          change m ≤ m * (L * p) + k
          have : m ≤ m * (L * p) := Nat.le_mul_of_pos_right m (Nat.mul_pos hL hp); omega)
          Filter.tendsto_id
      filter_upwards [htend.eventually hlow_ev, Filter.eventually_ge_atTop 2] with m hm hm2
      have hge : k + 2 ≤ m * (L * p) + k := by
        have h1 : m ≤ m * (L * p) := Nat.le_mul_of_pos_right m (Nat.mul_pos hL hp)
        omega
      have hdiv : L ∣ (m * (L * p) + k) - (k + 1) + 1 := by
        have h1 : m ≤ m * (L * p) := Nat.le_mul_of_pos_right m (Nat.mul_pos hL hp)
        have h2 : (m * (L * p) + k) - (k + 1) + 1 = m * (L * p) := by omega
        rw [h2, show m * (L * p) = L * (m * p) by ring]
        exact dvd_mul_right L (m * p)
      have h1 := hm hdiv
      have hmod : (m * (L * p) + k) % p = r0 := by
        rw [show m * (L * p) + k = (m * L) * p + k by ring, Nat.mul_add_mod_self_right]
      have h2 := congrArg (Rat.cast (K := ℝ)) (hQ_eq (m * (L * p) + k) hge)
      rw [hmod] at h2
      simpa only [Rat.cast_natCast] using h1.trans h2.le
    exact poly_degree_ge_of_lower (Q r0) d p L k hp hL c hc hlow_m
  exact ⟨Q, hdeg_le, hdeg_eq, hQ_eq⟩

/-- **Ehrhart quasipolynomial counts of the integer point sets** (Kiah, Puleo and
Milenkovic, Theorem 3.3). Let `S` be a nonempty set of `(k + 1)`-grams over an alphabet `α` with
decidable equality, and suppose that the restricted de Bruijn graph `D(S)` is strongly connected.
Let `λ = cycleLcm S` be the least common multiple of the lengths of the cycles of `D(S)`. Then
there is a period `p ≥ 1` dividing `λ` such that, as functions of the word length `n` for
`n > ℓ = k + 1` (so `n - ℓ + 1 = n - k`), both `|𝓔(n;S)|` and `|𝓕(n;S)|` are quasipolynomials
of degree `|S| - |V(S)|` and period `p`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Theorem 3.3, proved in Section 4. -/
public theorem card_posSolutions_nonnegSolutions_isQuasiPolynomial {α : Type*}
    [DecidableEq α] {k : ℕ} (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty)
    (hS : IsStronglyConnected S) :
    ∃ p : ℕ, 0 < p ∧ p ∣ cycleLcm S ∧
      IsQuasiPolynomial (fun n => ((posSolutions S (n - k)).ncard : ℚ))
        (S.card - (nodes S).card) p (k + 2) ∧
      IsQuasiPolynomial (fun n => ((nonnegSolutions S (n - k)).ncard : ℚ))
        (S.card - (nodes S).card) p (k + 2) := by
  have hL : 0 < cycleLcm S := pos_cycleLcm S hne hS
  obtain ⟨Ppos, hPpos⟩ := posSolutions_count_isPoly_mod S hne hS
  obtain ⟨Pnn, hPnn⟩ := faceSolutions_count_isPoly_mod S hne hS ∅
  have hface_empty : ∀ N, faceSolutions S ∅ N = nonnegSolutions S N := fun N => by
    ext u; simp [faceSolutions]
  have hO_nn := nonnegSolutions_isBigO' S hne hS
  have hlow_pos := posSolutions_lower_bound' S hne hS
  have hpos_le_nn : ∀ N, (posSolutions S N).ncard ≤ (nonnegSolutions S N).ncard := fun N =>
    Set.ncard_le_ncard (fun u hu => ⟨hu.1, fun s => (hu.2 s).le⟩) (nonnegSolutions_finite' S N)
  have hO_pos : Asymptotics.IsBigO Filter.atTop
      (fun n => ((posSolutions S (n - k)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card)) := by
    refine Asymptotics.IsBigO.trans ?_ hO_nn
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    simpa only [Real.norm_natCast] using (Nat.cast_le.mpr (hpos_le_nn (n - k)) :
      ((posSolutions S (n - k)).ncard : ℝ) ≤ (nonnegSolutions S (n - k)).ncard)
  have hlow_nn : ∃ L : ℕ, 0 < L ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop,
      L ∣ n - (k + 1) + 1 →
        c * (n : ℝ) ^ (S.card - (nodes S).card) ≤ ((nonnegSolutions S (n - k)).ncard : ℝ) := by
    obtain ⟨L, hL', c, hc, hlow⟩ := hlow_pos
    refine ⟨L, hL', c, hc, ?_⟩
    filter_upwards [hlow] with n hn hdiv
    exact (hn hdiv).trans (Nat.cast_le.mpr (hpos_le_nn (n - k)))
  refine ⟨cycleLcm S, hL, dvd_refl _, ?_, ?_⟩
  · exact isQuasiPolynomial_of_poly_mod_bounds (fun N => (posSolutions S N).ncard)
      (S.card - (nodes S).card) (cycleLcm S) k hL Ppos hPpos hO_pos hlow_pos
  · exact isQuasiPolynomial_of_poly_mod_bounds (fun N => (nonnegSolutions S N).ncard)
      (S.card - (nodes S).card) (cycleLcm S) k hL Pnn
      (fun N hN => by simpa only [hface_empty N] using hPnn N hN) hO_nn hlow_nn

end DegreeExtraction

/-! ### Section 5: Corollary 3.4 and unrestricted `ℓ`-grams -/

section ThetaPrimeCorollaries

variable {α : Type*} [DecidableEq α] {k : ℕ}

omit [DecidableEq α] in
private lemma closed_periodic' {N : ℕ} (hN : 0 < N) {x : Fin (N + k) → α}
    (hx : IsClosedWord k N x) :
    ∀ i (hi : i < N + k), x ⟨i, hi⟩ = x ⟨i % N, by have := Nat.mod_lt i hN; omega⟩ := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases h : i < N
    · simp [Nat.mod_eq_of_lt h]
    · obtain ⟨j, rfl⟩ : ∃ j, i = N + j := ⟨i - N, by omega⟩
      have hj : j < k := by omega
      have := congrFun hx ⟨j, hj⟩
      simp only [firstNode, lastNode] at this
      rw [← this, ih j (by omega) (by omega)]
      simp [Nat.add_mod_left]

private lemma posSolutions_subset_profilesFromTo_self (S : Finset (Fin (k + 1) → α))
    (hS : IsStronglyConnected S) {N : ℕ} (hN : 0 < N) (z : Fin k → α) (hz : z ∈ nodes S) :
    posSolutions S N ⊆ profilesFromTo S N z z := by
  intro u hu
  obtain ⟨x, hxAll, hxCl, hxProf⟩ := posSolutions_subset_closedProfiles S hS hN hu
  -- Find an arc `s ∈ S` starting or ending at `z`
  have hpos_z : ∃ i0 : Fin N, firstNode k N (fun j => x ⟨(i0.1 + j.1) % N,
      by have := Nat.mod_lt (i0.1 + j.1) hN; omega⟩) = z := by
    have hgram_rot : ∀ (r : ℕ) (i : Fin N),
        gram k N (fun j => x ⟨(r + j.1) % N, by have := Nat.mod_lt (r + j.1) hN; omega⟩) i =
          gram k N x ⟨(r + i.1) % N, Nat.mod_lt _ hN⟩ := by
      intro r i; funext j
      simp only [gram]
      rw [closed_periodic' hN hxCl ((r + i.1) % N + j.1)
        (by have := Nat.mod_lt (r + i.1) hN; omega)]
      congr 1; ext
      simp only [Nat.mod_add_mod, show r + (i.1 + j.1) = r + i.1 + j.1 by omega]
    rcases mem_union.mp hz with hinit | htail
    · obtain ⟨s, hs, hs_init⟩ := mem_image.mp hinit
      have hpos_s : 0 < profile k N x s := by
        have h1 : (profile k N x s : ℤ) = u ⟨s, hs⟩ := by
          have := congrFun hxProf ⟨s, hs⟩
          simpa [restrictedProfile] using this
        have h2 := hu.2 ⟨s, hs⟩
        omega
      obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hpos_s
      have hi0_eq : gram k N x i0 = s := (mem_filter.mp hi0).2
      refine ⟨i0, ?_⟩
      funext j
      simp only [firstNode]
      rw [← hs_init, ← hi0_eq, Fin.init, gram]
      exact (closed_periodic' hN hxCl (i0.1 + j.1) (by omega)).symm
    · obtain ⟨s, hs, hs_tail⟩ := mem_image.mp htail
      have hpos_s : 0 < profile k N x s := by
        have h1 : (profile k N x s : ℤ) = u ⟨s, hs⟩ := by
          have := congrFun hxProf ⟨s, hs⟩
          simpa [restrictedProfile] using this
        have h2 := hu.2 ⟨s, hs⟩
        omega
      obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hpos_s
      have hi0_eq : gram k N x i0 = s := (mem_filter.mp hi0).2
      refine ⟨⟨(i0.1 + 1) % N, Nat.mod_lt _ hN⟩, ?_⟩
      funext j
      simp only [firstNode]
      rw [← hs_tail, ← hi0_eq, Fin.tail, gram]
      have hper := (closed_periodic' hN hxCl (i0.1 + (j.1 + 1)) (by omega)).symm
      refine Eq.trans ?_ (hper.trans rfl)
      congr 1; ext; simp only [Nat.mod_add_mod]; congr 1; omega
  obtain ⟨i0, hi0⟩ := hpos_z
  let y : Fin (N + k) → α := fun j =>
    x ⟨(i0.1 + j.1) % N, by have := Nat.mod_lt (i0.1 + j.1) hN; omega⟩
  have hy_gram : ∀ i : Fin N,
      gram k N y i = gram k N x ⟨(i0.1 + i.1) % N, Nat.mod_lt _ hN⟩ := by
    intro i; funext j
    simp only [gram, y]
    rw [closed_periodic' hN hxCl ((i0.1 + i.1) % N + j.1)
      (by have := Nat.mod_lt (i0.1 + i.1) hN; omega)]
    congr 1; ext
    simp only [Nat.mod_add_mod, show i0.1 + (i.1 + j.1) = i0.1 + i.1 + j.1 by omega]
  refine ⟨y, fun i => by rw [hy_gram]; exact hxAll _, hi0, ?_, ?_⟩
  · rw [← hi0]
    funext j
    simp only [lastNode, firstNode, y]
    congr 1; ext
    simp only [show i0.1 + (N + j.1) = (i0.1 + j.1) + N by omega, Nat.add_mod_right]
  · rw [← hxProf]
    funext s
    simp only [restrictedProfile, profile, hy_gram]
    congr 1
    refine Finset.card_bij (fun i _ => ⟨(i0.1 + i.1) % N, Nat.mod_lt _ hN⟩) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi
    · intro i1 _ i2 _ heq
      have h1 : (i0.1 + i1.1) % N = (i0.1 + i2.1) % N := congrArg Fin.val heq
      have h2 : i1.1 = i2.1 := by
        have h1' : (i0.1 + i1.1) ≡ (i0.1 + i2.1) [MOD N] := h1
        have h2' := Nat.ModEq.add_left_cancel' i0.1 h1'
        rwa [Nat.ModEq, Nat.mod_eq_of_lt i1.isLt, Nat.mod_eq_of_lt i2.isLt] at h2'
      exact Fin.ext h2
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      let idx : Fin N := ⟨(j.1 + (N - i0.1 % N)) % N, Nat.mod_lt _ hN⟩
      have hidx : (i0.1 + idx.1) % N = j.1 := by
        simp only [idx]
        have h1 : i0.1 % N < N := Nat.mod_lt _ hN
        have hdiv : N * (i0.1 / N) + i0.1 % N = i0.1 := Nat.div_add_mod i0.1 N
        have hmul : N * (i0.1 / N + 1) = N * (i0.1 / N) + N := by rw [Nat.mul_add, mul_one]
        rw [Nat.add_mod_mod, show i0.1 + (j.1 + (N - i0.1 % N)) = j.1 + N * (i0.1 / N + 1) by
          omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      refine ⟨idx, ?_, Fin.ext hidx⟩
      simp only [mem_filter, mem_univ, true_and]
      rwa [show (⟨(i0.1 + idx.1) % N, Nat.mod_lt _ hN⟩ : Fin N) = j from Fin.ext hidx]

omit [DecidableEq α] in
private lemma exists_walk_word (S : Finset (Fin (k + 1) → α)) {a b : Fin k → α}
    (hpath : Relation.ReflTransGen (Arc S) a b) :
    ∃ (L : ℕ) (w : Fin (L + k) → α),
      AllGramsIn S L w ∧ firstNode k L w = a ∧ lastNode k L w = b := by
  induction hpath with
  | refl =>
    exact ⟨0, fun j => a ⟨j.1, by omega⟩, fun i => Fin.elim0 i,
      funext fun j => rfl, funext fun j => by simp [lastNode]⟩
  | @tail b c _ harc ih =>
    obtain ⟨L, w, hwAll, hwFirst, hwLast⟩ := ih
    obtain ⟨s, hs, hsrc, htgt⟩ := harc
    let w' : Fin (L + 1 + k) → α := fun j =>
      if h : j.1 < L + k then w ⟨j.1, h⟩ else s (Fin.last k)
    refine ⟨L + 1, w', fun i => ?_, ?_, ?_⟩
    · by_cases hi : i.1 < L
      · have hgram : gram k (L + 1) w' i = gram k L w ⟨i.1, hi⟩ := by
          funext j
          simp only [gram, w']
          split_ifs with h
          · rfl
          · have := j.isLt; omega
        rw [hgram]; exact hwAll ⟨i.1, hi⟩
      · have hiL : i.1 = L := by omega
        have hgram : gram k (L + 1) w' i = s := by
          funext j
          simp only [gram, w', hiL]
          split_ifs with h
          · have hj : j.1 < k := by omega
            have h1 := congrFun (hwLast.trans hsrc.symm) ⟨j.1, hj⟩
            simp only [lastNode, Fin.init] at h1
            exact h1.trans (congrArg s (Fin.ext rfl))
          · congr 1; ext; simp; omega
        rw [hgram]; exact hs
    · funext j
      simp only [firstNode, w']
      split_ifs with h
      · exact congrFun hwFirst j
      · have := j.isLt; omega
    · funext j
      simp only [lastNode, w']
      split_ifs with h
      · have hj : j.1 + 1 < k := by omega
        have h1 := congrFun (hwLast.trans hsrc.symm) ⟨j.1 + 1, hj⟩
        have h2 := congrFun htgt j
        simp only [lastNode, Fin.init, Fin.tail] at h1 h2
        rw [← h2]
        have heq : (⟨j.1 + 1, hj⟩ : Fin k).castSucc = j.succ := by ext; simp
        rw [← heq, ← h1]
        congr 1; ext; simp; omega
      · have h2 := congrFun htgt j
        simp only [Fin.tail] at h2
        rw [← h2]
        congr 1; ext; simp; omega

private lemma profilesFromTo_ncard_le_closed (S : Finset (Fin (k + 1) → α))
    (hS : IsStronglyConnected S) (z z' : Fin k → α) (hz : z ∈ nodes S) (hz' : z' ∈ nodes S) :
    ∃ L : ℕ, ∀ N : ℕ, (profilesFromTo S N z z').ncard ≤ (closedProfiles S (N + L)).ncard := by
  obtain ⟨L, w, hwAll, hwFirst, hwLast⟩ := exists_walk_word S (hS z' hz' z hz)
  refine ⟨L, fun N => ?_⟩
  let c : S → ℤ := restrictedProfile S L w
  have hfin : (closedProfiles S (N + L)).Finite :=
    (nonnegSolutions_finite' S (N + L)).subset (closedProfiles_subset_nonnegSolutions S (N + L))
  refine Set.ncard_le_ncard_of_injOn (fun p => p + c) ?_ ?_ hfin
  · rintro p ⟨x, hxAll, hxFirst, hxLast, rfl⟩
    let xy : Fin (N + L + k) → α := fun j =>
      if h : j.1 < N + k then x ⟨j.1, h⟩ else w ⟨j.1 - N, by have := j.isLt; omega⟩
    have hxy_match : ∀ (j : Fin (N + L + k)) (hj : N ≤ j.1),
        xy j = w ⟨j.1 - N, by have := j.isLt; omega⟩ := by
      intro j hj
      simp only [xy]
      split_ifs with h
      · have hsub : j.1 - N < k := by omega
        have h1 := congrFun (hxLast.trans hwFirst.symm) ⟨j.1 - N, hsub⟩
        simp only [lastNode, firstNode] at h1
        rw [← h1]
        congr 1; ext; simp; omega
      · rfl
    have hxy_gram_l : ∀ i : Fin (N + L), (h : i.1 < N) →
        gram k (N + L) xy i = gram k N x ⟨i.1, h⟩ := by
      intro i hi; funext j
      simp only [gram, xy]
      split_ifs with h
      · rfl
      · have := j.isLt; omega
    have hxy_gram_r : ∀ i : Fin (N + L), (h : N ≤ i.1) →
        gram k (N + L) xy i = gram k L w ⟨i.1 - N, by omega⟩ := by
      intro i hi; funext j
      simp only [gram]
      rw [hxy_match ⟨i.1 + j.1, by have := i.isLt; have := j.isLt; omega⟩ (by dsimp; omega)]
      congr 1; ext; simp; omega
    refine ⟨xy, fun i => ?_, ?_, ?_⟩
    · by_cases hi : i.1 < N
      · rw [hxy_gram_l i hi]; exact hxAll _
      · rw [hxy_gram_r i (by omega)]; exact hwAll _
    · funext j
      simp only [firstNode, lastNode]
      have hfirst : xy ⟨j.1, by omega⟩ = z j := by
        simp only [xy]
        split_ifs with h
        · exact congrFun hxFirst j
        · have := j.isLt; omega
      have hlast : xy ⟨N + L + j.1, by omega⟩ = z j := by
        rw [hxy_match ⟨N + L + j.1, by omega⟩ (by dsimp; omega)]
        have h1 := congrFun hwLast j
        simp only [lastNode] at h1
        rw [← h1]
        congr 1; ext; simp; omega
      exact hfirst.trans hlast.symm
    · funext s
      simp only [Pi.add_apply, restrictedProfile, c, profile]
      have hsplit : (Finset.univ.filter fun i : Fin (N + L) => gram k (N + L) xy i = s.1).card =
          (Finset.univ.filter fun i : Fin N => gram k N x i = s.1).card +
          (Finset.univ.filter fun i : Fin L => gram k L w i = s.1).card := by
        rw [← Finset.card_filter_add_card_filter_not (fun i : Fin (N + L) => i.1 < N)]
        congr 1
        · refine Finset.card_bij (fun i hi => ⟨i.1, (mem_filter.mp hi).2⟩) ?_ ?_ ?_
          · intro i hi
            obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
            simp only [mem_filter, mem_univ, true_and] at hi1 ⊢
            rwa [← hxy_gram_l i hi2]
          · intro i1 _ i2 _ h
            exact Fin.ext (Fin.mk.inj h)
          · intro i hi
            simp only [mem_filter, mem_univ, true_and] at hi
            refine ⟨⟨i.1, by omega⟩, ?_, Fin.ext rfl⟩
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨by rw [hxy_gram_l _ i.isLt]; exact hi, i.isLt⟩
        · refine Finset.card_bij (fun i hi => ⟨i.1 - N, by
            have := (mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
          · intro i hi
            obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
            simp only [mem_filter, mem_univ, true_and] at hi1 ⊢
            rwa [← hxy_gram_r i (by omega)]
          · intro i1 hi1 i2 hi2 h
            have h1 := (mem_filter.mp hi1).2
            have h2 := (mem_filter.mp hi2).2
            have hv := congrArg Fin.val h
            simp only at hv
            exact Fin.ext (by omega)
          · intro i hi
            simp only [mem_filter, mem_univ, true_and] at hi
            refine ⟨⟨N + i.1, by omega⟩, ?_, Fin.ext (by simp)⟩
            simp only [mem_filter, mem_univ, true_and]
            refine ⟨?_, by omega⟩
            rw [hxy_gram_r ⟨N + i.1, by omega⟩ (by dsimp; omega)]
            simpa using hi
      rw [hsplit]; push_cast; rfl
  · intro p1 _ p2 _ h
    exact add_right_cancel h

private lemma profiles_isBigO (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty)
    (hS : IsStronglyConnected S) :
    Asymptotics.IsBigO Filter.atTop
      (fun n => ((profiles S (n - k)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card)) := by
  classical
  have hex : ∀ p : nodes S × nodes S, ∃ L : ℕ, ∀ N : ℕ,
      (profilesFromTo S N p.1.1 p.2.1).ncard ≤ (closedProfiles S (N + L)).ncard :=
    fun p => profilesFromTo_ncard_le_closed S hS p.1.1 p.2.1 p.1.2 p.2.2
  choose L hL using hex
  have hcover : ∀ N : ℕ, 0 < N →
      profiles S N ⊆ ⋃ p : nodes S × nodes S, profilesFromTo S N p.1.1 p.2.1 := by
    rintro N hN u ⟨x, hxAll, rfl⟩
    have hfirst : firstNode k N x ∈ nodes S := by
      have hg := hxAll ⟨0, hN⟩
      have heq : Fin.init (gram k N x ⟨0, hN⟩) = firstNode k N x := by
        funext j; simp [Fin.init, gram, firstNode]
      rw [← heq]
      exact mem_union_left _ (mem_image_of_mem _ hg)
    have hlast : lastNode k N x ∈ nodes S := by
      have hg := hxAll ⟨N - 1, by omega⟩
      have heq : Fin.tail (gram k N x ⟨N - 1, by omega⟩) = lastNode k N x := by
        funext j
        simp only [Fin.tail, gram, lastNode, Fin.val_succ]
        congr 1; ext; simp; omega
      rw [← heq]
      exact mem_union_right _ (mem_image_of_mem _ hg)
    exact Set.mem_iUnion.mpr ⟨(⟨firstNode k N x, hfirst⟩, ⟨lastNode k N x, hlast⟩),
      x, hxAll, rfl, rfl, rfl⟩
  have hclosed_O : Asymptotics.IsBigO Filter.atTop
      (fun n => ((closedProfiles S (n - k)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card)) :=
    (card_closedProfiles_isThetaPrime S hne hS).1
  have hterm_O : ∀ p : nodes S × nodes S, Asymptotics.IsBigO Filter.atTop
      (fun n => ((closedProfiles S (n - k + L p)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card)) := by
    intro p
    have hshift : Asymptotics.IsBigO Filter.atTop
        (fun n => ((closedProfiles S ((n + L p) - k)).ncard : ℝ))
        (fun n => ((n + L p : ℕ) : ℝ) ^ (S.card - (nodes S).card)) :=
      hclosed_O.comp_tendsto (Filter.tendsto_add_atTop_nat (L p))
    have hpow_O : Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ => ((n + L p : ℕ) : ℝ) ^ (S.card - (nodes S).card))
        (fun n : ℕ => (n : ℝ) ^ (S.card - (nodes S).card)) := by
      refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (S.card - (nodes S).card)) ?_
      filter_upwards [Filter.eventually_ge_atTop (max 1 (L p))] with n hn
      rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _),
        Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _), ← mul_pow]
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      have hLp : L p ≤ n := (le_max_right 1 (L p)).trans hn
      exact_mod_cast (by omega : n + L p ≤ 2 * n)
    refine (hshift.trans hpow_O).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    rw [show n + L p - k = n - k + L p by omega]
  have hsum_O : Asymptotics.IsBigO Filter.atTop
      (fun n => ∑ p : nodes S × nodes S, ((closedProfiles S (n - k + L p)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card)) := by
    have h := Asymptotics.IsBigO.sum (s := (Finset.univ : Finset (nodes S × nodes S)))
      fun p _ => hterm_O p
    exact h.congr' (Filter.Eventually.of_forall fun n => by simp [Finset.sum_apply])
      Filter.EventuallyEq.rfl
  refine Asymptotics.IsBigO.trans ?_ hsum_O
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
  rw [one_mul, Real.norm_natCast,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
  have hN : 0 < n - k := by omega
  have hfin_p : ∀ p : nodes S × nodes S,
      (profilesFromTo S (n - k) p.1.1 p.2.1).Finite := fun p => by
    let box : Finset (S → ℤ) := Fintype.piFinset fun _ => Finset.Icc 0 ((n - k : ℕ) : ℤ)
    refine box.finite_toSet.subset ?_
    rintro u ⟨x, hxAll, _, _, rfl⟩
    refine Fintype.mem_piFinset.mpr fun s => Finset.mem_Icc.mpr ⟨by simp [restrictedProfile], ?_⟩
    have hsum := sum_restrictedProfile S hxAll
    calc restrictedProfile S (n - k) x s
        ≤ ∑ t : S, restrictedProfile S (n - k) x t :=
          Finset.single_le_sum (fun t _ => by simp [restrictedProfile]) (mem_univ s)
      _ = ((n - k : ℕ) : ℤ) := hsum
  have hbiUnion_le : ∀ (I : Finset (nodes S × nodes S)),
      (⋃ p ∈ I, profilesFromTo S (n - k) p.1.1 p.2.1).ncard ≤
        ∑ p ∈ I, (profilesFromTo S (n - k) p.1.1 p.2.1).ncard := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp
    | @insert a I ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  have hcard_le : (profiles S (n - k)).ncard ≤
      ∑ p : nodes S × nodes S, (profilesFromTo S (n - k) p.1.1 p.2.1).ncard := by
    calc (profiles S (n - k)).ncard
        ≤ (⋃ p : nodes S × nodes S, profilesFromTo S (n - k) p.1.1 p.2.1).ncard :=
          Set.ncard_le_ncard (hcover (n - k) hN) (Set.finite_iUnion hfin_p)
      _ ≤ ∑ p : nodes S × nodes S, (profilesFromTo S (n - k) p.1.1 p.2.1).ncard := by
          have : (⋃ p : nodes S × nodes S, profilesFromTo S (n - k) p.1.1 p.2.1) =
              ⋃ p ∈ (Finset.univ : Finset (nodes S × nodes S)),
                profilesFromTo S (n - k) p.1.1 p.2.1 := by ext x; simp
          rw [this]
          exact hbiUnion_le Finset.univ
  have hle2 : (profiles S (n - k)).ncard ≤
      ∑ p : nodes S × nodes S, (closedProfiles S (n - k + L p)).ncard :=
    hcard_le.trans (Finset.sum_le_sum fun p _ => hL p (n - k))
  exact_mod_cast hle2

private lemma nonempty_of_mem_nodes {S : Finset (Fin (k + 1) → α)} {z : Fin k → α}
    (hz : z ∈ nodes S) : S.Nonempty := by
  rcases mem_union.mp hz with h | h <;>
  · obtain ⟨s, hs, _⟩ := mem_image.mp h
    exact ⟨s, hs⟩

private lemma profiles_finite (S : Finset (Fin (k + 1) → α)) (N : ℕ) :
    (profiles S N).Finite := by
  let box : Finset (S → ℤ) := Fintype.piFinset fun _ => Finset.Icc 0 (N : ℤ)
  refine box.finite_toSet.subset ?_
  rintro u ⟨x, hxAll, rfl⟩
  refine Fintype.mem_piFinset.mpr fun s => Finset.mem_Icc.mpr ⟨by simp [restrictedProfile], ?_⟩
  have hsum := sum_restrictedProfile S hxAll
  calc restrictedProfile S N x s
      ≤ ∑ t : S, restrictedProfile S N x t :=
        Finset.single_le_sum (fun t _ => by simp [restrictedProfile]) (mem_univ s)
    _ = N := hsum

/-- **Order of growth with equal prescribed end nodes** (Kiah, Puleo and Milenkovic,
Corollary 3.4). Let `S` be a set of `(k + 1)`-grams over an alphabet `α` with decidable equality
whose restricted de Bruijn graph `D(S)` is strongly connected, and let `z ∈ V(S)`. Then the number
`|p𝓠(n;S,z → z)|` of restricted profiles of words of length `n` whose `ℓ`-grams lie in `S` and
whose first and last `k`-grams both equal `z`, `ℓ = k + 1`, is `Θ'(n ^ (|S| - |V(S)|))`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Corollary 3.4. -/
public theorem card_profilesFromTo_self_isThetaPrime {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hS : IsStronglyConnected S) (z : Fin k → α)
    (hz : z ∈ nodes S) :
    IsThetaPrime (k + 1) (fun n => ((profilesFromTo S (n - k) z z).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card)) := by
  have hne : S.Nonempty := nonempty_of_mem_nodes hz
  have hsub_cl : ∀ N, profilesFromTo S N z z ⊆ closedProfiles S N := by
    rintro N u ⟨x, hxAll, hxF, hxL, rfl⟩
    exact ⟨x, hxAll, hxF.trans hxL.symm, rfl⟩
  have hupper : Asymptotics.IsBigO Filter.atTop
      (fun n => ((profilesFromTo S (n - k) z z).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card)) := by
    refine Asymptotics.IsBigO.trans ?_ (card_closedProfiles_isThetaPrime S hne hS).1
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    have hfin : (closedProfiles S (n - k)).Finite :=
      (nonnegSolutions_finite' S (n - k)).subset (closedProfiles_subset_nonnegSolutions S (n - k))
    simpa only [Real.norm_natCast] using
      (Nat.cast_le.mpr (Set.ncard_le_ncard (hsub_cl (n - k)) hfin) :
        ((profilesFromTo S (n - k) z z).ncard : ℝ) ≤ (closedProfiles S (n - k)).ncard)
  obtain ⟨L, hL, c, hc, hlow⟩ := posSolutions_lower_bound' S hne hS
  refine ⟨hupper, L, hL, c, hc, ?_⟩
  filter_upwards [hlow, Filter.eventually_ge_atTop (k + 1)] with n hn hnk hdiv
  have hfin : (profilesFromTo S (n - k) z z).Finite :=
    (profiles_finite S (n - k)).subset fun u ⟨x, hxAll, _, _, h⟩ => ⟨x, hxAll, h⟩
  exact (hn hdiv).trans (Nat.cast_le.mpr (Set.ncard_le_ncard
    (posSolutions_subset_profilesFromTo_self S hS (by omega : 0 < n - k) z hz) hfin))

/-- **Order of growth for all words** (Kiah, Puleo and Milenkovic, Corollary 3.4). Let `S` be a
nonempty set of `(k + 1)`-grams over an alphabet `α` with decidable equality, and suppose that the
restricted de Bruijn graph `D(S)` is strongly connected. Then the number `|p𝓠(n;S)|` of
restricted profiles of words of length `n` whose `ℓ`-grams lie in `S`, `ℓ = k + 1`, is
`Θ'(n ^ (|S| - |V(S)|))`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Corollary 3.4. -/
public theorem card_profiles_isThetaPrime {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty) (hS : IsStronglyConnected S) :
    IsThetaPrime (k + 1) (fun n => ((profiles S (n - k)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card)) := by
  obtain ⟨L, hL, c, hc, hlow⟩ := (card_closedProfiles_isThetaPrime S hne hS).2
  refine ⟨profiles_isBigO S hne hS, L, hL, c, hc, ?_⟩
  filter_upwards [hlow] with n hn hdiv
  have hsub : closedProfiles S (n - k) ⊆ profiles S (n - k) :=
    fun u ⟨x, hxAll, _, h⟩ => ⟨x, hxAll, h⟩
  exact (hn hdiv).trans (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (profiles_finite S (n - k))))

/-- **Order of growth with a prescribed first node** (Kiah, Puleo and Milenkovic,
Corollary 3.4). Let `S` be a set of `(k + 1)`-grams over an alphabet `α` with decidable equality
whose restricted de Bruijn graph `D(S)` is strongly connected, and let `z ∈ V(S)`. Then the number
`|p𝓠(n;S,z → *)|` of restricted profiles of words of length `n` whose `ℓ`-grams lie in `S` and
whose first `k`-gram is `z`, `ℓ = k + 1`, is `Θ'(n ^ (|S| - |V(S)|))`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Corollary 3.4. -/
public theorem card_profilesFrom_isThetaPrime {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hS : IsStronglyConnected S) (z : Fin k → α)
    (hz : z ∈ nodes S) :
    IsThetaPrime (k + 1) (fun n => ((profilesFrom S (n - k) z).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card)) := by
  have hne : S.Nonempty := nonempty_of_mem_nodes hz
  have hupper : Asymptotics.IsBigO Filter.atTop
      (fun n => ((profilesFrom S (n - k) z).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card)) := by
    refine Asymptotics.IsBigO.trans ?_ (profiles_isBigO S hne hS)
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    have hsub : profilesFrom S (n - k) z ⊆ profiles S (n - k) :=
      fun u ⟨x, hxAll, _, h⟩ => ⟨x, hxAll, h⟩
    simpa only [Real.norm_natCast] using
      (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (profiles_finite S (n - k))) :
        ((profilesFrom S (n - k) z).ncard : ℝ) ≤ (profiles S (n - k)).ncard)
  obtain ⟨L, hL, c, hc, hlow⟩ := (card_profilesFromTo_self_isThetaPrime S hS z hz).2
  refine ⟨hupper, L, hL, c, hc, ?_⟩
  filter_upwards [hlow] with n hn hdiv
  have hsub : profilesFromTo S (n - k) z z ⊆ profilesFrom S (n - k) z :=
    fun u ⟨x, hxAll, hxF, _, h⟩ => ⟨x, hxAll, hxF, h⟩
  have hfin : (profilesFrom S (n - k) z).Finite :=
    (profiles_finite S (n - k)).subset fun u ⟨x, hxAll, _, h⟩ => ⟨x, hxAll, h⟩
  exact (hn hdiv).trans (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin))

/-- **Order of growth with a prescribed last node** (Kiah, Puleo and Milenkovic,
Corollary 3.4). Let `S` be a set of `(k + 1)`-grams over an alphabet `α` with decidable equality
whose restricted de Bruijn graph `D(S)` is strongly connected, and let `z' ∈ V(S)`. Then the
number `|p𝓠(n;S,* → z')|` of restricted profiles of words of length `n` whose `ℓ`-grams lie in
`S` and whose last `k`-gram is `z'`, `ℓ = k + 1`, is `Θ'(n ^ (|S| - |V(S)|))`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Corollary 3.4. -/
public theorem card_profilesTo_isThetaPrime {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hS : IsStronglyConnected S) (z' : Fin k → α)
    (hz' : z' ∈ nodes S) :
    IsThetaPrime (k + 1) (fun n => ((profilesTo S (n - k) z').ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card)) := by
  have hne : S.Nonempty := nonempty_of_mem_nodes hz'
  have hupper : Asymptotics.IsBigO Filter.atTop
      (fun n => ((profilesTo S (n - k) z').ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card)) := by
    refine Asymptotics.IsBigO.trans ?_ (profiles_isBigO S hne hS)
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    have hsub : profilesTo S (n - k) z' ⊆ profiles S (n - k) :=
      fun u ⟨x, hxAll, _, h⟩ => ⟨x, hxAll, h⟩
    simpa only [Real.norm_natCast] using
      (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (profiles_finite S (n - k))) :
        ((profilesTo S (n - k) z').ncard : ℝ) ≤ (profiles S (n - k)).ncard)
  obtain ⟨L, hL, c, hc, hlow⟩ := (card_profilesFromTo_self_isThetaPrime S hS z' hz').2
  refine ⟨hupper, L, hL, c, hc, ?_⟩
  filter_upwards [hlow] with n hn hdiv
  have hsub : profilesFromTo S (n - k) z' z' ⊆ profilesTo S (n - k) z' :=
    fun u ⟨x, hxAll, _, hxL, h⟩ => ⟨x, hxAll, hxL, h⟩
  have hfin : (profilesTo S (n - k) z').Finite :=
    (profiles_finite S (n - k)).subset fun u ⟨x, hxAll, _, h⟩ => ⟨x, hxAll, h⟩
  exact (hn hdiv).trans (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin))

/-- **Order of growth for unrestricted ℓ-grams** (Kiah, Puleo and Milenkovic, Theorem 3.3 and
Corollary 3.4 for `S = ⟦q⟧ ^ ℓ`). Let `q ≥ 1` and `k` be natural numbers and let `S` be the set of
all `(k + 1)`-grams over `Fin q`. Then the numbers `|p𝓠(n;q,ℓ)|` and `|p𝓠̄(n;q,ℓ)|` of profile
vectors of all words and of closed words of length `n` are both
`Θ'(n ^ (q ^ ℓ - q ^ (ℓ - 1)))` for `ℓ = k + 1`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Theorem 3.3 and Corollary 3.4. -/
public theorem card_profiles_univ_isThetaPrime (q k : ℕ) (hq : 0 < q) :
    IsThetaPrime (k + 1)
        (fun n => ((profiles (Finset.univ : Finset (Fin (k + 1) → Fin q)) (n - k)).ncard : ℝ))
        (fun n => (n : ℝ) ^ (q ^ (k + 1) - q ^ k)) ∧
      IsThetaPrime (k + 1)
        (fun n =>
          ((closedProfiles (Finset.univ : Finset (Fin (k + 1) → Fin q)) (n - k)).ncard : ℝ))
        (fun n => (n : ℝ) ^ (q ^ (k + 1) - q ^ k)) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let S : Finset (Fin (k + 1) → Fin q) := Finset.univ
  have hne : S.Nonempty := ⟨fun _ => ⟨0, hq⟩, mem_univ _⟩
  have hS : IsStronglyConnected S := isStronglyConnected_univ
  have hdeg : S.card - (nodes S).card = q ^ (k + 1) - q ^ k := by
    simpa only [S, Fintype.card_fin] using
      (card_univ_sub_card_nodes_univ (α := Fin q) (k := k))
  rw [← hdeg]
  exact ⟨card_profiles_isThetaPrime S hne hS, card_closedProfiles_isThetaPrime S hne hS⟩

end ThetaPrimeCorollaries

end WantedExt.Biology.ComputationalBiology.ProfileVectorsDeBruijnWanted
