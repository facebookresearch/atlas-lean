/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Refuting the cubic logarithmic local independence bound

This module defines the local independence condition and the cubic logarithmic assertion of
Erdős Problem 804, second question. For `r ≥ 8192`, a Bernoulli graph construction on `2 ^ r`
vertices bounds the edges in every prescribed vertex subset and excludes independent sets of
size `8192 * r ^ 2`.
Turán's theorem applied to complements supplies the required local independent sets. These
graphs refute the proposed global lower bound.

Sources:
- T. F. Bloom, Erdős Problems, Problem #804, https://www.erdosproblems.com/804.
- N. Alon and B. Sudakov, On graphs with subgraphs having large independence numbers,
  J. Graph Theory 56 (2007), 149–157,
  https://web.math.princeton.edu/~nalon/PDFS/erdoshajnal4.pdf.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.LocalIndependenceErdosProblem804Wanted

/-- Every induced subgraph of `G` on `m` vertices has an independent set of size at least `t`. -/
def HasLocalIndependence {n : ℕ} (G : SimpleGraph (Fin n)) (m t : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card = m → ∃ I ⊆ S, t ≤ I.card ∧ G.IsIndepSet (I : Set (Fin n))

/-- Erdős Problem 804, second question: `f((log n)³, n) ≫ (log n)³`. -/
def localIndependenceCubeLog : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    HasLocalIndependence G ⌊Real.log n ^ 3⌋₊ ⌈Real.log n⌉₊ →
      ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ c * Real.log n ^ 3 ≤ I.card

open MeasureTheory SimpleGraph Finset
  MathlibExt.Probability.Combinatorics.RandomSubset
  MathlibExt.Combinatorics.RamseyErdosLowerBound

private theorem exists_indep_of_edge_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (h : r * (2 * G.edgeFinset.card + Fintype.card V) < (Fintype.card V) ^ 2) :
    ∃ I : Finset V, r ≤ I.card ∧ G.IsIndepSet (I : Set V) := by
  classical
  by_contra! hnone
  have hfree : Gᶜ.CliqueFree (r + 1) := by
    intro I hI
    have hi : G.IsIndepSet (I : Set V) := G.isClique_compl.mp hI.1
    have hIc : I.card = r + 1 := hI.card_eq
    have hc := hnone I (by omega : r ≤ I.card)
    exact hc hi
  have hT := hfree.card_edgeFinset_le
  have hmul := mul_turanNumber_le (n := Fintype.card V) (r := r)
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [disjoint_edgeFinset]
    exact disjoint_compl_right
  have hsum : G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
    have hun : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        by_cases hab : a = b
        · subst b; simp
        · by_cases hadj : G.Adj a b <;> simp [compl_adj, hab, hadj]
    rw [← Finset.card_union_of_disjoint hdisj, hun, card_edgeFinset_top_eq_card_choose_two]
  have hchoose : 2 * (Fintype.card V).choose 2 =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
  have hm : 0 < Fintype.card V := by
    by_contra hz
    have : Fintype.card V = 0 := by omega
    simp [this] at h
  have hr : 0 < r := by
    by_contra hz
    have : r = 0 := by omega
    subst this
    exact hnone ∅ (by simp) (by simp)
  have hmul' : 2 * r * Gᶜ.edgeFinset.card ≤ (r - 1) * (Fintype.card V) ^ 2 :=
    (Nat.mul_le_mul_left (2 * r) hT).trans hmul
  have hm' : Fintype.card V - 1 + 1 = Fintype.card V := by omega
  have hr' : r - 1 + 1 = r := by omega
  have hsumr := congrArg (fun a : ℕ => 2 * r * a) hsum
  have hchooser := congrArg (fun a : ℕ => r * a) hchoose
  have hmr := congrArg (fun a : ℕ => r * Fintype.card V * a) hm'
  have hrm := congrArg (fun a : ℕ => a * (Fintype.card V) ^ 2) hr'
  nlinarith

open scoped Classical in
private theorem card_edges_induce_pairGraph {n : ℕ} (ω : Pair n → Bool)
    (S : Finset (Fin n)) :
    ((pairGraph ω).induce (S : Set (Fin n))).edgeFinset.card =
      ((pairsIn S).filter (fun e => ω e = true)).card := by
  classical
  rw [← (pairGraph ω).card_filter_edgeFinset_toFinset_subset S]
  let f (e : Sym2 (Fin n)) (he : e ∈
      (pairGraph ω).edgeFinset.filter (fun e => e.toFinset ⊆ S)) : Pair n :=
    ⟨e.toFinset, (pairGraph ω).card_toFinset_mem_edgeFinset ⟨e, (mem_filter.mp he).1⟩⟩
  apply card_bij f
  · intro e he
    refine mem_filter.mpr ⟨?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
    · obtain ⟨heG, -⟩ := mem_filter.mp he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨hab, ht⟩ := (mem_edgeFinset.mp heG)
        simpa only [f, Sym2.toFinset_mk_eq] using ht
  · intro e he e' he' h
    apply Sym2.ext
    intro x
    have hf := congrArg Subtype.val h
    change e.toFinset = e'.toFinset at hf
    simp only [← Sym2.mem_toFinset, hf]
  · intro E hE
    obtain ⟨hS, hω⟩ := mem_filter.mp hE
    have hsub : E.val ⊆ S := (mem_filter.mp hS).2
    obtain ⟨a, b, hab, heab⟩ := card_eq_two.mp E.prop
    have hEeq : E = ⟨{a, b}, card_pair hab⟩ := Subtype.ext heab
    have heG : s(a, b) ∈ (pairGraph ω).edgeFinset := by
      apply mem_edgeFinset.mpr
      exact ⟨hab, by simpa only [hEeq] using hω⟩
    have he : s(a, b) ∈ (pairGraph ω).edgeFinset.filter (fun e => e.toFinset ⊆ S) :=
      mem_filter.mpr ⟨heG, by simpa only [Sym2.toFinset_mk_eq, heab] using hsub⟩
    refine ⟨s(a, b), he, ?_⟩
    apply Subtype.ext
    exact Sym2.toFinset_mk_eq.trans heab.symm

private theorem exists_indicator {n m k a : ℕ} (p : unitInterval)
    (h : (n.choose m : ℝ) * (m.choose 2).choose k * (p : ℝ) ^ k +
      (n.choose a : ℝ) * (1 - (p : ℝ)) ^ (a.choose 2) < 1) :
    ∃ ω : Pair n → Bool,
      (∀ S : Finset (Fin n), S.card = m →
        ((pairsIn S).filter (fun e => ω e = true)).card < k) ∧
      (pairGraph ω)ᶜ.CliqueFree a := by
  classical
  let μ := randomSubsetLaw (fun _ : Pair n => p)
  let ms := (univ : Finset (Fin n)).powersetCard m
  let as := (univ : Finset (Fin n)).powersetCard a
  let dense := ⋃ S ∈ ms, ⋃ E ∈ (pairsIn S).powersetCard k, containsEvent E
  let large := ⋃ S ∈ as, avoidEvent (pairsIn S)
  have hsingle : ∀ S ∈ ms,
      μ.real (⋃ E ∈ (pairsIn S).powersetCard k, containsEvent E) ≤
        ((m.choose 2).choose k : ℝ) * (p : ℝ) ^ k := by
    intro S hS
    have hE : ∀ E ∈ (pairsIn S).powersetCard k,
        μ.real (containsEvent E) = (p : ℝ) ^ k := by
      intro E hE
      rw [randomSubsetLaw_real_containsEvent, prod_const, (mem_powersetCard.mp hE).2]
    calc
      _ ≤ ∑ E ∈ (pairsIn S).powersetCard k, μ.real (containsEvent E) :=
        measureReal_biUnion_finset_le _ _
      _ = _ := by
        rw [sum_congr rfl hE, sum_const, nsmul_eq_mul, card_powersetCard, card_pairsIn,
          (mem_powersetCard.mp hS).2]
  have hdense : μ.real dense ≤
      (n.choose m : ℝ) * (m.choose 2).choose k * (p : ℝ) ^ k := by
    calc
      _ ≤ ∑ S ∈ ms, μ.real (⋃ E ∈ (pairsIn S).powersetCard k, containsEvent E) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ ms, ((m.choose 2).choose k : ℝ) * (p : ℝ) ^ k :=
        sum_le_sum hsingle
      _ = _ := by simp [ms, mul_assoc]
  have hlarge : μ.real large ≤
      (n.choose a : ℝ) * (1 - (p : ℝ)) ^ (a.choose 2) := by
    have hS : ∀ S ∈ as,
        μ.real (avoidEvent (pairsIn S)) = (1 - (p : ℝ)) ^ (a.choose 2) := by
      intro S hS
      rw [randomSubsetLaw_real_avoidEvent, prod_const, card_pairsIn,
        (mem_powersetCard.mp hS).2]
    calc
      _ ≤ ∑ S ∈ as, μ.real (avoidEvent (pairsIn S)) :=
        measureReal_biUnion_finset_le _ _
      _ = _ := by rw [sum_congr rfl hS]; simp [as]
  have hbad : μ.real (dense ∪ large) < 1 :=
    (measureReal_union_le _ _).trans_lt ((add_le_add hdense hlarge).trans_lt h)
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ dense ∪ large := by
    by_contra! hall
    have hu : dense ∪ large = Set.univ := Set.eq_univ_of_forall hall
    rw [hu, probReal_univ] at hbad
    exact lt_irrefl _ hbad
  refine ⟨ω, ?_, ?_⟩
  · intro S hS
    by_contra! hcard
    obtain ⟨E, hE, hc⟩ := exists_subset_card_eq hcard
    have he : E ⊆ pairsIn S := hE.trans (filter_subset _ _)
    have hωE : ω ∈ containsEvent E := fun e he => (mem_filter.mp (hE he)).2
    exact hω (Or.inl (Set.mem_iUnion₂.mpr
      ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS⟩,
        Set.mem_iUnion₂.mpr ⟨E, mem_powersetCard.mpr ⟨he, hc⟩, hωE⟩⟩))
  · by_contra hfree
    obtain ⟨S, hS, hall⟩ := exists_of_isContained ω false
      ((not_cliqueFree_iff_top_isContained a).mp hfree)
    exact hω (Or.inr (Set.mem_iUnion₂.mpr ⟨S, hS, hall⟩))

private theorem choose_mul_pow_le_exp {N k : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    (N.choose k : ℝ) * p ^ k ≤ Real.exp (2 * p * N - k * Real.log 2) := by
  by_cases hk : k ≤ N
  · have hterm : (N.choose k : ℝ) * p ^ k * 2 ^ k ≤ (1 + 2 * p) ^ N := by
      calc
        _ = (2 * p) ^ k * 1 ^ (N - k) * (N.choose k : ℝ) := by ring
        _ ≤ ∑ i ∈ range (N + 1), (2 * p) ^ i * 1 ^ (N - i) * (N.choose i : ℝ) :=
          single_le_sum (s := range (N + 1))
            (f := fun i => (2 * p) ^ i * (1 : ℝ) ^ (N - i) * (N.choose i : ℝ))
            (fun i hi => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
        _ = (2 * p + 1) ^ N := (add_pow _ _ _).symm
        _ = _ := by rw [add_comm]
    have hexp : (1 + 2 * p) ^ N ≤ Real.exp (2 * p * N) := by
      calc
        _ ≤ (Real.exp (2 * p)) ^ N :=
          pow_le_pow_left₀ (by positivity)
            (by simpa only [add_comm] using Real.add_one_le_exp (2 * p)) _
        _ = Real.exp (2 * p * N) := by
          rw [← Real.exp_nat_mul]
          congr 1; ring
    calc
      _ ≤ (1 + 2 * p) ^ N / 2 ^ k :=
        (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).mpr hterm
      _ ≤ Real.exp (2 * p * N) / 2 ^ k :=
        div_le_div_of_nonneg_right hexp (by positivity)
      _ = _ := by rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  · simp only [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero, zero_mul]
    exact (Real.exp_pos _).le

private theorem independent_union_bound_le_exp {n a : ℕ} {p : ℝ}
    (hn : 0 < n) (hp : p ≤ 1) :
    (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) ≤
      Real.exp (a * Real.log n - p * a.choose 2) := by
  have hchoose : (n.choose a : ℝ) ≤ (n : ℝ) ^ a := by
    exact_mod_cast Nat.choose_le_pow n a
  have hq : (1 - p) ^ (a.choose 2) ≤ Real.exp (-p * a.choose 2) := by
    calc
      _ ≤ (Real.exp (-p)) ^ (a.choose 2) :=
        pow_le_pow_left₀ (sub_nonneg.mpr hp) (Real.one_sub_le_exp_neg _) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    _ ≤ (n : ℝ) ^ a * Real.exp (-p * a.choose 2) :=
      mul_le_mul hchoose hq (by positivity) (by positivity)
    _ = Real.exp (a * Real.log n) * Real.exp (-p * a.choose 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hn)]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem log_parameters (r : ℕ) (hr : 8192 ≤ r) :
    (r : ℝ) / 2 ≤ Real.log (2 ^ r : ℕ) ∧
      Real.log (2 ^ r : ℕ) ≤ r ∧
      (r : ℝ) ^ 3 / 16 ≤ (⌊Real.log (2 ^ r : ℕ) ^ 3⌋₊ : ℝ) ∧
      (⌊Real.log (2 ^ r : ℕ) ^ 3⌋₊ : ℝ) ≤ (r : ℝ) ^ 3 ∧
      ⌈Real.log (2 ^ r : ℕ)⌉₊ ≤ r := by
  have hrR : (8192 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hlo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hhi : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog : Real.log (2 ^ r : ℕ) = (r : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hLlo : (r : ℝ) / 2 ≤ Real.log (2 ^ r : ℕ) := by
    rw [hlog]
    nlinarith [mul_le_mul_of_nonneg_left hlo hr0]
  have hLhi : Real.log (2 ^ r : ℕ) ≤ r := by
    rw [hlog]
    nlinarith [mul_le_mul_of_nonneg_left hhi hr0]
  have hL0 : 0 ≤ Real.log (2 ^ r : ℕ) := by linarith
  have hcubelo : (r : ℝ) ^ 3 / 8 ≤ Real.log (2 ^ r : ℕ) ^ 3 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ r / 2) hLlo 3
    nlinarith
  have hcubihi : Real.log (2 ^ r : ℕ) ^ 3 ≤ (r : ℝ) ^ 3 :=
    pow_le_pow_left₀ hL0 hLhi 3
  have hfloor := Nat.lt_floor_add_one (Real.log (2 ^ r : ℕ) ^ 3)
  have hr3 : (8192 : ℝ) ^ 3 ≤ (r : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hrR 3
  refine ⟨hLlo, hLhi, ?_, ?_, ?_⟩
  · nlinarith
  · exact (Nat.floor_le (by positivity)).trans hcubihi
  · exact Nat.ceil_le.mpr hLhi

private theorem quotient_parameters (r : ℕ) (hr : 8192 ≤ r) :
    (r : ℝ) ^ 2 / 128 ≤ (r ^ 2 / 64 : ℕ) ∧
      (r ^ 2 / 64 : ℕ) ≤ (r : ℝ) ^ 2 / 64 := by
  have hrR : (8192 : ℝ) ≤ r := by exact_mod_cast hr
  have hr2 : (8192 : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hrR 2
  have hu : (r ^ 2 / 64 : ℕ) * 64 ≤ r ^ 2 := Nat.div_mul_le_self _ _
  have hl : r ^ 2 < ((r ^ 2 / 64 : ℕ) + 1) * 64 := by omega
  have huR : (r ^ 2 / 64 : ℕ) * (64 : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast hu
  have hlR : (r : ℝ) ^ 2 < ((r ^ 2 / 64 : ℕ) + (1 : ℝ)) * 64 := by exact_mod_cast hl
  constructor <;> nlinarith

private theorem probability_bound (r m : ℕ) (hr : 8192 ≤ r)
    (hmlo : (r : ℝ) ^ 3 / 16 ≤ m) (hmhi : (m : ℝ) ≤ (r : ℝ) ^ 3) :
    let p : ℝ := 1 / (1024 * r)
    let k := m * (r ^ 2 / 64) + 1
    let a := 8192 * r ^ 2
    ((2 ^ r).choose m : ℝ) * (m.choose 2).choose k * p ^ k +
      ((2 ^ r).choose a : ℝ) * (1 - p) ^ (a.choose 2) < 1 := by
  let p : ℝ := 1 / (1024 * r)
  let k := m * (r ^ 2 / 64) + 1
  let a := 8192 * r ^ 2
  change ((2 ^ r).choose m : ℝ) * (m.choose 2).choose k * p ^ k +
    ((2 ^ r).choose a : ℝ) * (1 - p) ^ (a.choose 2) < 1
  have hrR : (8192 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith only [hrR]
  have hr2 : (8192 : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hrR 2
  have hr3 : (8192 : ℝ) ^ 3 ≤ (r : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hrR 3
  have hm1 : (1 : ℝ) ≤ m := by linarith only [hr3, hmlo]
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    apply (div_le_one (by positivity : (0 : ℝ) < 1024 * r)).mpr
    linarith only [hrR]
  have hn : 0 < (2 ^ r : ℕ) := by positivity
  have hlog := (log_parameters r hr).2.1
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hchoose : ((2 ^ r).choose m : ℝ) ≤ (2 ^ r : ℕ) ^ m := by
    exact_mod_cast Nat.choose_le_pow (2 ^ r) m
  have hdlo := (quotient_parameters r hr).1
  have hklo : (m : ℝ) * (r : ℝ) ^ 2 / 128 ≤ k := by
    have h := mul_le_mul_of_nonneg_left hdlo (Nat.cast_nonneg m)
    have hk : (k : ℝ) = (m : ℝ) * (r ^ 2 / 64 : ℕ) + 1 := by simp [k]
    nlinarith only [h, hk]
  have hC : (2 : ℝ) * m.choose 2 ≤ (m : ℝ) ^ 2 := by
    have h := Nat.div_mul_le_self (m * (m - 1)) 2
    rw [← Nat.choose_two_right] at h
    have hm : m * (m - 1) ≤ m ^ 2 := by
      simpa only [sq] using Nat.mul_le_mul_left m (Nat.sub_le m 1)
    have hR : (m.choose 2 : ℝ) * 2 ≤ (m : ℝ) ^ 2 := by exact_mod_cast h.trans hm
    nlinarith only [hR]
  have hpC : 2 * p * m.choose 2 ≤ (m : ℝ) * (r : ℝ) ^ 2 / 1024 := by
    have hcm : (m : ℝ) ^ 2 ≤ (m : ℝ) * (r : ℝ) ^ 3 := by
      nlinarith only [mul_le_mul_of_nonneg_left hmhi (Nat.cast_nonneg m)]
    calc
      _ = (2 * m.choose 2 : ℝ) / (1024 * r) := by dsimp [p]; ring
      _ ≤ ((m : ℝ) * (r : ℝ) ^ 3) / (1024 * r) :=
        div_le_div_of_nonneg_right (hC.trans hcm) (by positivity)
      _ = _ := by field_simp
  have hkl : (m : ℝ) * (r : ℝ) ^ 2 / 256 ≤ (k : ℝ) * Real.log 2 := by
    nlinarith only [hklo, mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg k)]
  have hmr : (8192 : ℝ) * m * r ≤ (m : ℝ) * (r : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hrR hr0.le
    nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)]
  have hlocalexp : (m : ℝ) * Real.log (2 ^ r : ℕ) +
      2 * p * m.choose 2 - k * Real.log 2 ≤ -(r : ℝ) := by
    have hL := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)
    have hmR := mul_le_mul_of_nonneg_right hm1 hr0.le
    nlinarith only [hpC, hkl, hmr, hL, hmR]
  have hlocal : ((2 ^ r).choose m : ℝ) * (m.choose 2).choose k * p ^ k ≤
      Real.exp (-(r : ℝ)) := by
    calc
      _ = ((2 ^ r).choose m : ℝ) * (((m.choose 2).choose k : ℝ) * p ^ k) := by ring
      _ ≤ (2 ^ r : ℕ) ^ m * Real.exp (2 * p * m.choose 2 - k * Real.log 2) :=
        mul_le_mul hchoose (choose_mul_pow_le_exp hp0) (by positivity) (by positivity)
      _ = Real.exp ((m : ℝ) * Real.log (2 ^ r : ℕ)) *
          Real.exp (2 * p * m.choose 2 - k * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hn)]
      _ = Real.exp ((m : ℝ) * Real.log (2 ^ r : ℕ) +
          2 * p * m.choose 2 - k * Real.log 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hlocalexp
  have haR : (a : ℝ) = 8192 * (r : ℝ) ^ 2 := by simp [a]
  have ha2 : (2 : ℝ) ≤ a := by rw [haR]; nlinarith only [hr2]
  have ha1 : 1 ≤ a := by exact_mod_cast (by linarith only [ha2] : (1 : ℝ) ≤ a)
  have hCa : (a : ℝ) ^ 2 / 4 ≤ a.choose 2 := by
    have he : 2 * a.choose 2 = a * (a - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    have heR : (2 : ℝ) * a.choose 2 = (a : ℝ) * (a - 1) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub ha1, Nat.cast_one] using
        congrArg (fun x : ℕ => (x : ℝ)) he
    nlinarith only [heR, mul_nonneg (Nat.cast_nonneg a) (sub_nonneg.mpr ha2)]
  have hpa : (16384 : ℝ) * (r : ℝ) ^ 3 ≤ p * a.choose 2 := by
    calc
      _ = (a : ℝ) ^ 2 / (4096 * r) := by rw [haR]; field_simp; ring
      _ = ((a : ℝ) ^ 2 / 4) / (1024 * r) := by ring
      _ ≤ (a.choose 2 : ℝ) / (1024 * r) :=
        div_le_div_of_nonneg_right hCa (by positivity)
      _ = _ := by dsimp [p]; ring
  have hr3r : (r : ℝ) ≤ (r : ℝ) ^ 3 := by
    nlinarith only [mul_nonneg hr0.le (by nlinarith only [hr2] : 0 ≤ (r : ℝ) ^ 2 - 1)]
  have hglobalexp : (a : ℝ) * Real.log (2 ^ r : ℕ) - p * a.choose 2 ≤ -(r : ℝ) := by
    have hL := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg a)
    have haMul : (a : ℝ) * r = 8192 * (r : ℝ) ^ 3 := by rw [haR]; ring
    rw [haMul] at hL
    nlinarith only [hL, hpa, hr3r]
  have hglobal : ((2 ^ r).choose a : ℝ) * (1 - p) ^ (a.choose 2) ≤
      Real.exp (-(r : ℝ)) :=
    (independent_union_bound_le_exp hn hp1).trans (Real.exp_le_exp.mpr hglobalexp)
  have hexp : Real.exp (-(r : ℝ)) < 1 / 2 := by
    have hpos : (2 : ℝ) < Real.exp (r : ℝ) := by
      have h := Real.add_one_le_exp (r : ℝ)
      linarith only [h, hrR]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hpos
  linarith only [add_le_add hlocal hglobal, hexp]

private theorem graph_family (r : ℕ) (hr : 8192 ≤ r) :
    ∃ G : SimpleGraph (Fin (2 ^ r)),
      HasLocalIndependence G ⌊Real.log (2 ^ r : ℕ) ^ 3⌋₊ ⌈Real.log (2 ^ r : ℕ)⌉₊ ∧
      ∀ I : Finset (Fin (2 ^ r)), G.IsIndepSet (I : Set (Fin (2 ^ r))) →
        I.card < 8192 * r ^ 2 := by
  classical
  let m := ⌊Real.log (2 ^ r : ℕ) ^ 3⌋₊
  let d := r ^ 2 / 64
  let k := m * d + 1
  let a := 8192 * r ^ 2
  have hrR : (8192 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith only [hrR]
  have hp0 : (0 : ℝ) ≤ 1 / (1024 * r) := by positivity
  have hp1 : (1 : ℝ) / (1024 * r) ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℝ) < 1024 * r)).mpr
    linarith only [hrR]
  let p : unitInterval := ⟨1 / (1024 * r), hp0, hp1⟩
  obtain ⟨-, -, hmlo, hmhi, ht⟩ := log_parameters r hr
  obtain ⟨ω, hdense, hfree⟩ := exists_indicator (n := 2 ^ r) (m := m) (k := k) (a := a) p
    (probability_bound r m hr hmlo hmhi)
  let G := pairGraph ω
  refine ⟨G, ?_, ?_⟩
  · intro S hS
    let H := G.induce (S : Set (Fin (2 ^ r)))
    have hcard : Fintype.card S = m := by simpa only [Fintype.card_coe] using hS
    have hE : H.edgeFinset.card ≤ m * d := by
      have h := hdense S hS
      rw [← card_edges_induce_pairGraph ω S] at h
      dsimp [k] at h
      simpa only [H, G] using Nat.le_of_lt_succ h
    have hdhi := (quotient_parameters r hr).2
    have hr2 : (8192 : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hrR 2
    have hgap : (32 : ℝ) * r < (r : ℝ) ^ 3 := by
      have h := mul_lt_mul_of_pos_right (by nlinarith only [hr2] : (32 : ℝ) < (r : ℝ) ^ 2) hr0
      nlinarith only [h]
    have hsmall : (r : ℝ) * (2 * (d : ℝ) + 1) < m := by
      have h := mul_le_mul_of_nonneg_left hdhi hr0.le
      nlinarith only [h, hmlo, hgap]
    have hm0 : (0 : ℝ) < m := by
      have hnonneg : 0 ≤ (r : ℝ) * (2 * (d : ℝ) + 1) := by positivity
      linarith only [hsmall, hnonneg]
    have hboundR : (r : ℝ) * (2 * H.edgeFinset.card + m) < (m : ℝ) ^ 2 := by
      have hER : (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * d := by exact_mod_cast hE
      have hmul := mul_lt_mul_of_pos_left hsmall hm0
      have hEmul := mul_le_mul_of_nonneg_left hER hr0.le
      nlinarith only [hmul, hEmul]
    have hbound : r * (2 * H.edgeFinset.card + Fintype.card S) < (Fintype.card S) ^ 2 := by
      rw [hcard]
      exact_mod_cast hboundR
    obtain ⟨J, hJcard, hJ⟩ := exists_indep_of_edge_bound H r hbound
    let e : S ↪ Fin (2 ^ r) := ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨J.map e, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨u, -, rfl⟩ := mem_map.mp hx
      exact u.prop
    · simpa only [card_map] using ht.trans hJcard
    · intro x hx y hy hxy hadj
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact hJ hu hv (fun h => hxy (congrArg Subtype.val h)) hadj
  · intro I hI
    by_contra! hsize
    obtain ⟨J, hJI, hJa⟩ := exists_subset_card_eq hsize
    exact hfree J ⟨G.isClique_compl.mpr (hI.mono (Finset.coe_subset.mpr hJI)), hJa⟩


/-- **Resolution of Erdős Problem 804, second question.** It is not the case that there is a real
$c > 0$ such that for all sufficiently large $n$, every simple graph on $\{0, \dots, n-1\}$ in which
every set of $\lfloor (\log n)^3 \rfloor$ vertices contains an independent set of at least
$\lceil \log n \rceil$ vertices (natural logarithm) has an independent set of at least
$c\,(\log n)^3$ vertices. Equivalently, for every $c > 0$ there are infinitely many $n$ with such a
graph whose independent sets all have fewer than $c\,(\log n)^3$ vertices. That is, the proposition
[Erdős Problem 804, second question](local-independence-cube-log.md) is false. Alon and Sudakov
(2007), abstract: "Let $G$ be a graph on $n$ vertices in which every induced subgraph on
$s = \log^3 n$ vertices has an independent set of size at least $t = \log n$. What is the largest
$q = q(n)$ so that every such $G$ must contain an independent set of size at least $q$? This is one
of several related questions raised by Erdős and Hajnal. We show that
$q(n) = \Theta(\log^2 n/\log\log n)$, …" (exponents as printed; the text layer of the authors' PDF
drops them).

Source: T. F. Bloom, Erdős Problems, Problem #804, https://www.erdosproblems.com/804.

Source: N. Alon and B. Sudakov, On graphs with subgraphs having large independence numbers, J. Graph
Theory 56 (2007), 149–157. Quoted from the authors' copy,
https://www.cs.tau.ac.il/~nogaa/PDFS/erdoshajnal4.pdf. -/
public theorem localIndependenceCubeLog_refuted : ¬ localIndependenceCubeLog := by
  intro ⟨c, hc, hEventually⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEventually
  obtain ⟨R, hR⟩ := exists_nat_gt (65536 / c)
  let r := max 8192 (max N R)
  have hr : 8192 ≤ r := le_max_left _ _
  have hrN : N ≤ r := (le_max_left N R).trans (le_max_right _ _)
  have hrR : R ≤ r := (le_max_right N R).trans (le_max_right _ _)
  have hr0 : (0 : ℝ) < r := by
    have h : (8192 : ℝ) ≤ r := by exact_mod_cast hr
    linarith only [h]
  have hcr : (65536 : ℝ) < c * r := by
    have hR' : (65536 : ℝ) < (R : ℝ) * c := (div_lt_iff₀ hc).mp hR
    have hrr : (R : ℝ) ≤ r := by exact_mod_cast hrR
    nlinarith only [hR', mul_le_mul_of_nonneg_right hrr hc.le]
  have hLlo := (log_parameters r hr).1
  have hcube : (r : ℝ) ^ 3 / 8 ≤ Real.log (2 ^ r : ℕ) ^ 3 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ r / 2) hLlo 3
    nlinarith only [h]
  have hcoeff : (8192 : ℝ) * (r : ℝ) ^ 2 < c * (r : ℝ) ^ 3 / 8 := by
    nlinarith only [mul_lt_mul_of_pos_right hcr (sq_pos_of_pos hr0)]
  have hbound : (8192 * r ^ 2 : ℕ) < c * Real.log (2 ^ r : ℕ) ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hcube hc.le
    have hR : (8192 : ℝ) * (r : ℝ) ^ 2 < c * Real.log (2 ^ r : ℕ) ^ 3 := by
      nlinarith only [hcoeff, h]
    exact_mod_cast hR
  obtain ⟨G, hlocal, hglobal⟩ := graph_family r hr
  obtain ⟨I, hI, hcard⟩ := hN (2 ^ r) (hrN.trans Nat.lt_two_pow_self.le) G hlocal
  have hsmall : (I.card : ℝ) < (8192 * r ^ 2 : ℕ) := by exact_mod_cast hglobal I hI
  linarith only [hsmall, hbound, hcard]

end MathlibExt.GraphTheory.LocalIndependenceErdosProblem804Wanted
