/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.Probability.Combinatorics.RandomSubset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Cycles in a finite random digraph with loops

Each ordered pair of vertices is independently present with probability `p`, including the
pairs on the diagonal. A loop suffices for a cycle. For the upper bound, a simple directed
cycle of length `k` has `k` different choices of starting vertex, but only one edge set.
-/

@[expose] public section

open Finset Function MeasureTheory unitInterval
open MathlibExt.Probability.Combinatorics.RandomSubset

namespace Digraph

variable {V : Type*}

private noncomputable def cycleEdges {k : ℕ} (f : Fin (k + 1) → V) : Finset (V × V) := by
  classical exact univ.image (fun i => (f (i + 1), f i))

private lemma cycleEdges_card {k : ℕ} (f : Fin (k + 1) ↪ V) :
    (cycleEdges f).card = k + 1 := by
  classical
  have hinj : Injective (fun i => (f (i + 1), f i)) :=
    fun _ _ h => f.injective (congrArg Prod.snd h)
  simp [cycleEdges, card_image_of_injective _ hinj]

private lemma cycleEdges_shift {k : ℕ} (f : Fin (k + 1) → V) (a : Fin (k + 1)) :
    cycleEdges (fun i => f (a + i)) = cycleEdges f := by
  classical
  ext x
  simp only [cycleEdges, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨a + i, by simp [add_assoc]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨-a + i, by simp [← add_assoc]⟩

private noncomputable def cycleFamily (V : Type*) [Fintype V] (k : ℕ) :
    Finset (Finset (V × V)) := by
  classical exact univ.filter fun s => ∃ f : Fin (k + 1) ↪ V, cycleEdges f = s

private lemma mem_cycleFamily [Fintype V] {k : ℕ} {s : Finset (V × V)} :
    s ∈ cycleFamily V k ↔ ∃ f : Fin (k + 1) ↪ V, cycleEdges f = s := by
  classical simp [cycleFamily]

-- Marking the start of an unrooted cycle gives an injective encoding by a vertex word.
private lemma card_cycleFamily_mul_le (V : Type*) [Fintype V] (k : ℕ) :
    (cycleFamily V k).card * (k + 1) ≤ Fintype.card V ^ (k + 1) := by
  classical
  let rep (s : ↥(cycleFamily V k)) := (mem_cycleFamily.mp s.property).choose
  have hrep (s : ↥(cycleFamily V k)) : cycleEdges (rep s) = s.val :=
    (mem_cycleFamily.mp s.property).choose_spec
  let word (x : ↥(cycleFamily V k) × Fin (k + 1)) (i : Fin (k + 1)) := rep x.1 (x.2 + i)
  have hi : Injective word := by
    rintro ⟨s, a⟩ ⟨t, b⟩ h
    have H := congrArg cycleEdges h
    change cycleEdges (fun i => rep s (a + i)) = cycleEdges (fun i => rep t (b + i)) at H
    rw [cycleEdges_shift, cycleEdges_shift, hrep, hrep] at H
    have hst : s = t := Subtype.ext H
    subst t
    have hab : a = b := (rep s).injective (by simpa [word] using congrFun h 0)
    cases hab
    rfl
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective word hi

-- A predecessor chosen at each vertex of a finite source-free set has a periodic orbit.
private lemma exists_cycleFamily_of_not_isAcyclic [Fintype V] {G : Digraph V}
    (h : ¬ G.IsAcyclic) : ∃ k ∈ range (Fintype.card V),
      ∃ s ∈ cycleFamily V k, ∀ e ∈ s, G.Adj e.1 e.2 := by
  classical
  rw [isAcyclic_iff_wellFounded, WellFounded.wellFounded_iff_has_min] at h
  push Not at h
  obtain ⟨S, ⟨v, hv⟩, hS⟩ := h
  have hpred (x : S) : ∃ y : S, G.Adj y x := by
    obtain ⟨y, hy, hyx⟩ := hS x x.property
    exact ⟨⟨y, hy⟩, hyx⟩
  choose f hf using hpred
  let v₀ : S := ⟨v, hv⟩
  obtain ⟨a, b, heq, hne⟩ : ∃ a b : ℕ, f^[a] v₀ = f^[b] v₀ ∧ a ≠ b := by
    simpa [Injective] using not_injective_infinite_finite (f^[·] v₀)
  have periodic (a b : ℕ) (hlt : a < b) (hab : f^[b] v₀ = f^[a] v₀) :
      f^[a] v₀ ∈ periodicPts f := by
    refine mk_mem_periodicPts (Nat.sub_pos_of_lt hlt) ?_
    change f^[b - a] (f^[a] v₀) = f^[a] v₀
    rwa [← iterate_add_apply, Nat.sub_add_cancel hlt.le]
  obtain ⟨x, hx⟩ : (periodicPts f).Nonempty := by
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact ⟨_, periodic a b hab heq.symm⟩
    · exact ⟨_, periodic b a hba heq⟩
  have hpos := minimalPeriod_pos_of_mem_periodicPts hx
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e : Fin (k + 1) ↪ V :=
    ⟨fun i => (f^[i.val] x).val, fun i j hij => Fin.ext <|
      iterate_injOn_Iio_minimalPeriod (by simpa [hk] using i.isLt)
        (by simpa [hk] using j.isLt) (Subtype.ext hij)⟩
  have hl : k + 1 ≤ Fintype.card V := by simpa using Fintype.card_le_of_embedding e
  refine ⟨k, mem_range.mpr hl, cycleEdges e, mem_cycleFamily.mpr ⟨e, rfl⟩, ?_⟩
  intro edge hedge
  obtain ⟨i, _, rfl⟩ := mem_image.mp hedge
  have hval : ((i + 1 : Fin (k + 1)) : ℕ) = (i.val + 1) % (k + 1) := by
    simp [Fin.val_add, Fin.val_one, Nat.add_mod_mod]
  change G.Adj (f^[(i + 1 : Fin (k + 1)).val] x).val (f^[i.val] x).val
  have hiter := iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := i.val + 1)
  rw [hk] at hiter
  rw [hval, hiter, iterate_succ_apply']
  exact hf _

/-- On a finite vertex type `V`, include every ordered pair (loops included) independently with
probability `p ∈ [0,1]`. The chance of a directed cycle is at least `1 - exp(-|V| p)`, since
any one of the `|V|` possible loops suffices. This bound does not require `|V| p < 1`.
Sources: W. Hordijk, M. Steel and S. A. Kauffman, *Molecular Diversity Required for the
Formation of Autocatalytic Sets*, Life 9 (2019), Theorem 1, proof of the lower bound,
https://doi.org/10.3390/life9010023. -/
theorem one_sub_exp_le_probability_not_isAcyclic (V : Type*) [Fintype V] (p : I) :
    1 - Real.exp (-(Fintype.card V * (p : ℝ))) ≤
      (randomSubsetLaw (fun _ : V × V => p)).real {ω | ¬ (mk' (curry ω)).IsAcyclic} := by
  classical
  let D := (univ : Finset V).map (⟨fun v => (v, v), fun _ _ h => congrArg Prod.fst h⟩ : V ↪ V × V)
  let law := randomSubsetLaw (fun _ : V × V => p)
  have hsub : (avoidEvent D)ᶜ ⊆ {ω | ¬ (mk' (curry ω)).IsAcyclic} := by
    intro ω h ha
    apply h
    intro edge he
    obtain ⟨v, _, rfl⟩ := mem_map.mp he
    have hn := ha.irrefl v
    change ¬ ω (v, v) = true at hn
    change ω (v, v) = false
    simpa using hn
  have hbound : (1 - (p : ℝ)) ^ Fintype.card V ≤ Real.exp (-(Fintype.card V * (p : ℝ))) := by
    rw [← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) (Real.one_sub_le_exp_neg _) _
  calc
    _ ≤ 1 - (1 - (p : ℝ)) ^ Fintype.card V := by linarith
    _ = law.real (avoidEvent D)ᶜ := by
      rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ,
        randomSubsetLaw_real_avoidEvent]
      simp [D]
    _ ≤ _ := measureReal_mono hsub

/-- On a finite vertex type `V`, include each ordered pair (including each loop) independently
with probability `p ∈ [0,1]`. If `μ = |V| p < 1`, the probability of a directed cycle is at
most `-log(1 - μ)`. A directed cycle may have length one.
Sources: W. Hordijk, M. Steel and S. A. Kauffman, *Molecular Diversity Required for the
Formation of Autocatalytic Sets*, Life 9 (2019), Theorem 1, https://doi.org/10.3390/life9010023. -/
theorem probability_not_isAcyclic_le_neg_log (V : Type*) [Fintype V] (p : I)
    (hμ : Fintype.card V * (p : ℝ) < 1) :
    (randomSubsetLaw (fun _ : V × V => p)).real {ω | ¬ (mk' (curry ω)).IsAcyclic} ≤
      -Real.log (1 - Fintype.card V * (p : ℝ)) := by
  classical
  let law := randomSubsetLaw (fun _ : V × V => p)
  haveI : IsProbabilityMeasure law := inferInstanceAs (IsProbabilityMeasure (randomSubsetLaw _))
  let U (k : ℕ) := ⋃ s ∈ cycleFamily V k, containsEvent s
  let μ := Fintype.card V * (p : ℝ)
  have h0 : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) p.2.1
  have hsub : {ω | ¬ (mk' (curry ω)).IsAcyclic} ⊆ ⋃ k ∈ range (Fintype.card V), U k := by
    intro ω h
    obtain ⟨k, hk, s, hs, hedge⟩ := exists_cycleFamily_of_not_isAcyclic h
    exact Set.mem_iUnion₂.mpr ⟨k, hk, Set.mem_iUnion₂.mpr ⟨s, hs, hedge⟩⟩
  have hterm (k : ℕ) : law.real (U k) ≤ μ ^ (k + 1) / (k + 1) := by
    have count : ((cycleFamily V k).card : ℝ) * (k + 1) ≤ (Fintype.card V : ℝ) ^ (k + 1) := by
      exact_mod_cast card_cycleFamily_mul_le V k
    calc
      _ ≤ ∑ s ∈ cycleFamily V k, law.real (containsEvent s) := measureReal_biUnion_finset_le _ _
      _ = ∑ _s ∈ cycleFamily V k, (p : ℝ) ^ (k + 1) := by
        apply sum_congr rfl
        intro s hs
        obtain ⟨f, rfl⟩ := mem_cycleFamily.mp hs
        simp [law, randomSubsetLaw_real_containsEvent, cycleEdges_card]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)]
        simpa [μ, mul_pow, mul_right_comm] using
          mul_le_mul_of_nonneg_right count (pow_nonneg p.2.1 (k + 1))
  calc
    _ ≤ law.real (⋃ k ∈ range (Fintype.card V), U k) := measureReal_mono hsub
    _ ≤ ∑ k ∈ range (Fintype.card V), law.real (U k) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ range (Fintype.card V), μ ^ (k + 1) / (k + 1) := sum_le_sum fun k _ => hterm k
    _ ≤ _ := sum_le_hasSum _ (fun _ _ => by positivity)
      (Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg h0).trans_lt hμ))

end Digraph
