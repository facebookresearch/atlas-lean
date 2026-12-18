/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.MeetCoins
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Polynomial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The tracker polynomials of a nibble round

One round of the nibble for the sparsified pseudorandom matching result (Corollary 4.3 of
D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), 537–618) tracks, for vertex sets `S`, the number of
vertices of `S` covered by the round matching and the weight
$\Phi(S) = \sum_{e} |S \cap e|$ of the surviving edges, and, for vertices `v`, the degree after
the round. This file defines five polynomials in the coins of the round (see
`PseudorandomMatching.RoundLaw`) and bounds each tracker by them, for every outcome:

* `sum_roundMatching_ge_covLin_sub_covQuad`: covered vertices of `S` $\ge$ `covLin` $-$
  `covQuad`;
* `setWeight_survivors_ge`: $\Phi(S)$ after the round $\ge \Phi(S) -$ `survLin`;
* `degree_survivors_le_degLin`: the degree of `v` after the round is at most
  $d_H(v) -$ `degLin` $+$ `degQuad`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Finset
open MathlibExt.Probability.Combinatorics.RandomSubset

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

variable {V : Type} [DecidableEq V] {H : Finset (Finset V)}

-- **Weight of a vertex set.** For a finite hypergraph $H$ on a vertex set $V$ and a finite set $S
-- \subseteq V$, the weight of $S$ is the real number $\Phi_H(S) = \sum_{e \in H} |S \cap e|$, the
-- number of pairs $(v, e)$ with $e \in H$ and $v \in S \cap e$.
noncomputable def setWeight (H : Finset (Finset V)) (S : Finset V) : ℝ :=
  ∑ e ∈ H, ((S ∩ e).card : ℝ)

-- The edges of `H` (as elements of `H`) that meet `S`.
def covJ (H : Finset (Finset V)) (S : Finset V) : Finset {e // e ∈ H} :=
  H.attach.filter fun e => (S ∩ e.1).Nonempty

-- The edges of `H` (as elements of `H`) that contain `v`.
def degJ (H : Finset (Finset V)) (v : V) : Finset {e // e ∈ H} :=
  H.attach.filter fun e => v ∈ e.1

-- **Number of fired coins in a set of coins.**
def firedCount (ω : Coin H → Bool) (A : Finset (Coin H)) : ℕ :=
  (A.filter fun c => ω c = true).card

-- **Coverage, linear part.** $\sum_{e \in H} |S \cap e|\, t_e$: the weight of the selected edges.
noncomputable def covLin (H : Finset (Finset V)) (S : Finset V) (ω : Coin H → Bool) : ℝ :=
  ipoly (covJ H S) (fun e => {Sum.inl e}) (fun e => ((S ∩ e.1).card : ℝ)) ω

-- **Coverage, quadratic part.** $\sum_{e \in H} \sum_{c} |S \cap e|\, t_e t_c$, `c` ranging over
-- the other coins hitting `e`.
noncomputable def covQuad (H : Finset (Finset V)) (S : Finset V) (ω : Coin H → Bool) : ℝ :=
  ipoly ((covJ H S).sigma fun e => otherCoins H e.1) (fun j => {Sum.inl j.1, j.2})
    (fun j => ((S ∩ j.1.1).card : ℝ)) ω

-- **Lost weight, linear part.** $\sum_{e \in H} \sum_{c} |S \cap e|\, t_c$, `c` ranging over the
-- coins hitting `e`.
noncomputable def survLin (H : Finset (Finset V)) (S : Finset V) (ω : Coin H → Bool) : ℝ :=
  ipoly ((covJ H S).sigma fun e => hitCoinsOf H e.1) (fun j => {j.2})
    (fun j => ((S ∩ j.1.1).card : ℝ)) ω

-- **Degree, linear part.** $\sum_{e \ni v} \sum_{c} t_c$, `c` ranging over the coins meeting
-- `e \ {v}` other than that of `e`.
noncomputable def degLin (H : Finset (Finset V)) (v : V) (ω : Coin H → Bool) : ℝ :=
  ipoly ((degJ H v).sigma fun e => meetCoins H e.1 (e.1.erase v)) (fun j => {j.2})
    (fun _ => 1) ω

-- **Degree, quadratic part.** $\sum_{e \ni v} \binom{N_e}{2}$ with $N_e$ the number of fired coins
-- among those meeting `e \ {v}` other than that of `e`, written as a sum over ordered pairs of
-- distinct coins with weight `1/2`.
noncomputable def degQuad (H : Finset (Finset V)) (v : V) (ω : Coin H → Bool) : ℝ :=
  ipoly ((degJ H v).sigma fun e => (meetCoins H e.1 (e.1.erase v)).offDiag)
    (fun j => {j.2.1, j.2.2}) (fun _ => 1 / 2) ω

/-! ### Sums over coins -/

omit [DecidableEq V] in
theorem sum_attach_filter {β : Type*} [AddCommMonoid β] (P : Finset V → Prop) [DecidablePred P]
    (g : Finset V → β) :
    ∑ e ∈ H.attach.filter (fun e => P e.1), g e.1 = ∑ e ∈ H.filter P, g e := by
  have hmap : (H.attach.filter fun e => P e.1).map (Function.Embedding.subtype _) =
      H.filter P := by
    ext x
    simp only [mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e.2, he⟩
    · rintro ⟨hx, hP⟩
      exact ⟨⟨x, hx⟩, hP, rfl⟩
  rw [← hmap, sum_map]
  rfl

omit [DecidableEq V] in
theorem sum_bitR_eq_firedCount (ω : Coin H → Bool) (A : Finset (Coin H)) :
    ∑ c ∈ A, bitR ω c = (firedCount ω A : ℝ) := by
  unfold bitR firedCount
  rw [sum_boole]

theorem sum_selOf (ω : Coin H → Bool) (w : Finset V → ℝ) :
    ∑ e ∈ selOf H ω, w e = ∑ e ∈ H.attach, w e.1 * bitR ω (Sum.inl e) := by
  rw [selOf, sum_filter, ← sum_attach H]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : ω (Sum.inl e) = true
  · have hex : ∃ h' : e.1 ∈ H, ω (Sum.inl ⟨e.1, h'⟩) = true := ⟨e.2, h⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hex)]
    simp [bitR, h]
  · have hex : ¬ ∃ h' : e.1 ∈ H, ω (Sum.inl ⟨e.1, h'⟩) = true := fun ⟨_, h'⟩ => h h'
    rw [ite_eq_right_of_eq_false _ _ (eq_false hex)]
    simp [bitR, h]

theorem sum_inl_map_bitR (ω : Coin H → Bool) (P : Finset V → Prop)
    [DecidablePred P] :
    ∑ c ∈ (H.attach.filter fun f => P f.1).map Function.Embedding.inl, bitR ω c =
      (((selOf H ω).filter P).card : ℝ) := by
  rw [sum_map]
  simp only [Function.Embedding.inl_apply, bitR]
  rw [sum_boole, filter_filter]
  congr 1
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp only [mem_filter, mem_map, mem_attach, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨f, ⟨hP, hω⟩, rfl⟩
    exact ⟨mem_selOf.2 ⟨f.2, hω⟩, hP⟩
  · rintro ⟨hx, hP⟩
    obtain ⟨h, hω⟩ := mem_selOf.1 hx
    exact ⟨⟨x, h⟩, ⟨hP, hω⟩, rfl⟩

theorem sum_inr_map_bitR [Fintype V] (ω : Coin H → Bool) (s : Finset V) :
    ∑ c ∈ s.map Function.Embedding.inr, bitR ω c = ((firedOf H ω ∩ s).card : ℝ) := by
  rw [sum_map]
  simp only [Function.Embedding.inr_apply, bitR]
  rw [sum_boole]
  congr 2
  ext u
  rw [mem_filter, mem_inter, mem_firedOf]
  exact and_comm

/-- The number of fired coins among the other coins hitting `e` is `conflicts`. -/
private theorem conflicts_eq_sum [Fintype V] (ω : Coin H → Bool) (e : Finset V) :
    (conflicts (selOf H ω) (firedOf H ω) e : ℝ) = ∑ c ∈ otherCoins H e, bitR ω c := by
  have h := sum_inl_map_bitR ω (fun f => f ≠ e ∧ (f ∩ e).Nonempty)
  rw [otherCoins, sum_union disjoint_inl_inr_map, h, sum_inr_map_bitR, conflicts]
  simp only [not_disjoint_iff_nonempty_inter, Nat.cast_add]

/-- The number of fired coins hitting `e` is `hits`. -/
private theorem hits_eq_sum [Fintype V] (ω : Coin H → Bool) (e : Finset V) :
    (hits (selOf H ω) (firedOf H ω) e : ℝ) = ∑ c ∈ hitCoinsOf H e, bitR ω c := by
  have h := sum_inl_map_bitR ω (fun f => (f ∩ e).Nonempty)
  rw [hitCoinsOf, sum_union disjoint_inl_inr_map, h, sum_inr_map_bitR, hits]
  simp only [not_disjoint_iff_nonempty_inter, Nat.cast_add]

omit [DecidableEq V] in
theorem sum_offDiag_bitR (ω : Coin H → Bool) (A : Finset (Coin H)) :
    ∑ x ∈ A.offDiag, bitR ω x.1 * bitR ω x.2 =
      (((A.filter fun c => ω c = true).offDiag.card : ℕ) : ℝ) := by
  have h : ∀ x : Coin H × Coin H, bitR ω x.1 * bitR ω x.2 =
      if ω x.1 = true ∧ ω x.2 = true then 1 else 0 := by
    intro x
    unfold bitR
    by_cases h1 : ω x.1 = true <;> by_cases h2 : ω x.2 = true <;> simp [h1, h2]
  simp_rw [h]
  rw [sum_boole]
  congr 2
  ext x
  simp only [mem_filter, mem_offDiag]
  tauto

/-! ### The links -/

theorem covLin_eq (S : Finset V) (ω : Coin H → Bool) :
    covLin H S ω = ∑ e ∈ selOf H ω, ((S ∩ e).card : ℝ) := by
  rw [sum_selOf, covLin, ipoly, covJ, sum_filter_of_ne]
  · exact sum_congr rfl fun e _ => by rw [prod_singleton]
  · intro e _ hne
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hne

theorem covQuad_eq [Fintype V] (S : Finset V) (ω : Coin H → Bool) :
    covQuad H S ω = ∑ e ∈ selOf H ω,
      ((S ∩ e).card : ℝ) * (conflicts (selOf H ω) (firedOf H ω) e : ℝ) := by
  rw [sum_selOf, covQuad, ipoly, sum_sigma, covJ, sum_filter_of_ne]
  · refine sum_congr rfl fun e _ => ?_
    rw [conflicts_eq_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun c hc => ?_
    have hne : (Sum.inl e : Coin H) ≠ c := fun h => inl_notMem_otherCoins e.2 (h ▸ hc)
    rw [prod_pair hne]
    ring
  · intro e _ hne
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hne

theorem survLin_eq [Fintype V] (S : Finset V) (ω : Coin H → Bool) :
    survLin H S ω = ∑ e ∈ H, ((S ∩ e).card : ℝ) * (hits (selOf H ω) (firedOf H ω) e : ℝ) := by
  rw [survLin, ipoly, sum_sigma, covJ, sum_filter_of_ne, ← sum_attach H]
  · refine sum_congr rfl fun e _ => ?_
    rw [hits_eq_sum, mul_sum]
    exact sum_congr rfl fun c _ => by rw [prod_singleton]
  · intro e _ hne
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hne

theorem degLin_eq (v : V) (ω : Coin H → Bool) :
    degLin H v ω = ∑ e ∈ H.filter (fun e => v ∈ e),
      (firedCount ω (meetCoins H e (e.erase v)) : ℝ) := by
  rw [degLin, ipoly, sum_sigma, degJ,
    ← sum_attach_filter (fun e => v ∈ e) (fun e => (firedCount ω (meetCoins H e (e.erase v)) : ℝ))]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_bitR_eq_firedCount]
  exact sum_congr rfl fun c _ => by rw [prod_singleton, one_mul]

theorem degQuad_eq (v : V) (ω : Coin H → Bool) :
    degQuad H v ω = ∑ e ∈ H.filter (fun e => v ∈ e),
      ((firedCount ω (meetCoins H e (e.erase v))).choose 2 : ℝ) := by
  rw [degQuad, ipoly, sum_sigma, degJ,
    ← sum_attach_filter (fun e => v ∈ e)
      (fun e => ((firedCount ω (meetCoins H e (e.erase v))).choose 2 : ℝ))]
  refine sum_congr rfl fun e _ => ?_
  have h1 : ∑ x ∈ (meetCoins H e.1 (e.1.erase v)).offDiag,
      (1 / 2 : ℝ) * ∏ i ∈ ({x.1, x.2} : Finset (Coin H)), bitR ω i =
      (1 / 2 : ℝ) * ∑ x ∈ (meetCoins H e.1 (e.1.erase v)).offDiag, bitR ω x.1 * bitR ω x.2 := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [prod_pair (mem_offDiag.1 hx).2.2]
  rw [h1, sum_offDiag_bitR, offDiag_card, Nat.cast_choose_two, firedCount,
    Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  ring

/-! ### The deterministic tracker bounds -/

-- **Covered vertices of `S`, lower bound.** For every outcome of the coins, the number of vertices
-- of `S` covered by the round matching, $\sum_{e \in M} |S \cap e|$, is at least
-- `covLin - covQuad`.
theorem sum_roundMatching_ge_covLin_sub_covQuad [Fintype V] (S : Finset V)
    (ω : Coin H → Bool) :
    covLin H S ω - covQuad H S ω ≤
      ∑ e ∈ roundMatching (selOf H ω) (firedOf H ω), ((S ∩ e).card : ℝ) := by
  rw [covLin_eq, covQuad_eq]
  exact sum_roundMatching_ge _ _ _ fun e _ => Nat.cast_nonneg _

-- **Surviving weight, lower bound.** For every outcome of the coins, $\Phi(S)$ after the round is
-- at least $\Phi(S) -$ `survLin`.
theorem setWeight_survivors_ge [Fintype V] (S : Finset V) (ω : Coin H → Bool) :
    setWeight H S - survLin H S ω ≤ setWeight (survivors H (selOf H ω) (firedOf H ω)) S := by
  rw [setWeight, setWeight, survLin_eq]
  exact sum_survivors_ge _ _ _ _ fun e _ => Nat.cast_nonneg _

-- **Degree after the round, upper bound.** For every outcome of the coins, the degree of `v` among
-- the surviving edges is at most $d_H(v) -$ `degLin` $+$ `degQuad`.
theorem degree_survivors_le_degLin [Fintype V] (v : V) (ω : Coin H → Bool) :
    (degree (survivors H (selOf H ω) (firedOf H ω)) v : ℝ) ≤
      degree H v - degLin H v ω + degQuad H v ω := by
  have heq : (survivors H (selOf H ω) (firedOf H ω)).filter (fun e => v ∈ e) =
      (H.filter fun e => v ∈ e).filter fun e => Disjoint e (hitSet (selOf H ω) (firedOf H ω)) := by
    rw [survivors, filter_filter, filter_filter]
    exact filter_congr fun _ _ => and_comm
  have hb := card_filter_le_sum_bonferroni (H.filter fun e => v ∈ e)
    (fun e => Disjoint e (hitSet (selOf H ω) (firedOf H ω)))
    (fun e => firedCount ω (meetCoins H e (e.erase v))) (fun e he hd => by
      obtain ⟨heH, hv⟩ := mem_filter.1 he
      have hsurv : e ∈ survivors H (selOf H ω) (firedOf H ω) := mem_filter.2 ⟨heH, hd⟩
      have hav : ω ∈ avoidEvent (insert (Sum.inl ⟨e, heH⟩) (otherCoins H e)) := by
        rw [← setOf_mem_survivors heH ⟨v, hv⟩]
        exact hsurv
      rw [firedCount, card_eq_zero, filter_eq_empty_iff]
      intro c hc hω
      have := hav c (mem_insert_of_mem (meetCoins_subset_otherCoins (erase_subset v e) hc))
      rw [hω] at this
      exact Bool.noConfusion this)
  rw [degree, heq, degLin_eq, degQuad_eq]
  refine hb.trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, degree]

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
