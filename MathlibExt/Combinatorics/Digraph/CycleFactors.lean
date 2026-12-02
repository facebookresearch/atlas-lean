/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.Combinatorics.SimpleGraph.AlonTarsi
import MathlibExt.LinearAlgebra.Matrix.VanDerWaerden

/-!
# The expected number of cycles in a cycle factor of a regular digraph

A cycle factor of a digraph is a permutation sending every vertex to an out-neighbour.
Each fixed point contributes one cycle via its loop. For a digraph on `n` vertices with
indegree and outdegree `d` at each vertex, the expected cycle count of a uniformly chosen
cycle factor is at most `8 n log₂ d / d` when `d ≥ 2`. In particular, the expectation
is `O(n log₂ d / d)` as in Theorem 1.1.

The proof combines the van der Waerden permanent bound with an entropy argument that exposes
the edges of a cycle factor in a random order. It is promoted from this repository's
FormalizedPapers formalization of Christoph, Draganić, Girão, Hurley, Michel and Müyesser,
*Cycle-factors of regular graphs via entropy*, arXiv:2507.19417v3, Theorem 1.1,
in the module `FormalizedPapers.Combinatorics.ChristophEtAl2025.CycleFactors.Main`.
-/

@[expose] public section

namespace Digraph

open scoped BigOperators
open Finset

/-- The finite set of permutations that follow an arc out of every vertex of `G`. -/
protected def cycleFactors {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] : Finset (Equiv.Perm V) :=
  Finset.univ.filter (fun σ => ∀ v, G.Adj v (σ v))

/-- A permutation belongs to the cycle factors exactly when all its arcs belong to `G`. -/
@[simp] theorem mem_cycleFactors {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] {σ : Equiv.Perm V} :
    σ ∈ G.cycleFactors ↔ ∀ v, G.Adj v (σ v) := by
  simp [Digraph.cycleFactors]

/-- Every permutation is a cycle factor of the complete digraph. -/
@[simp] theorem cycleFactors_top {V : Type*} [Fintype V] [DecidableEq V] :
    (⊤ : Digraph V).cycleFactors = univ := by
  ext σ
  simp

/-- An edgeless digraph on a nonempty vertex type has no cycle factors. -/
@[simp] theorem cycleFactors_bot {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] :
    (⊥ : Digraph V).cycleFactors = ∅ := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact eq_empty_iff_forall_notMem.mpr fun _ h => mem_cycleFactors.mp h v

/-- A cycle factor of a spanning subgraph is also a cycle factor of the larger digraph. -/
theorem cycleFactors_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G H : Digraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G ≤ H) : G.cycleFactors ⊆ H.cycleFactors :=
  fun _ hσ => mem_cycleFactors.mpr fun v => h (mem_cycleFactors.mp hσ v)

/-- The uniform average of the cycle counts of the cycle factors of `G`. Fixed points
count as cycles. The average is zero when there are no cycle factors. -/
noncomputable def expectedCycles {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] : ℝ :=
  G.cycleFactors.expect (fun σ => (MetaMathlibExt.cycleQuotientCount σ : ℝ))

/-- The expected cycle count is the total cycle count divided by the number of cycle factors. -/
theorem expectedCycles_eq_sum_div_card {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] :
    G.expectedCycles =
      (∑ σ ∈ G.cycleFactors, (MetaMathlibExt.cycleQuotientCount σ : ℝ)) / G.cycleFactors.card :=
  Finset.expect_eq_sum_div_card _ _

/-- The expected number of cycles is nonnegative. -/
theorem expectedCycles_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] : 0 ≤ G.expectedCycles := by
  rw [expectedCycles_eq_sum_div_card]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

section

attribute [local instance] Classical.propDecidable

private lemma log_sum_lower {α : Type*} {s : Finset α} {x : α → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hs : s.Nonempty) :
    (∑ i ∈ s, Real.log (x i)) ≤ (s.card : ℝ) *
      Real.log ((∑ i ∈ s, x i) / s.card) := by
  have hc : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_centerMass
    (t := s) (w := fun _ => (1 : ℝ)) (p := x) (fun _ _ => zero_le_one)
    (by simpa using hc) hx
  simp only [Finset.centerMass, Finset.sum_const, nsmul_eq_mul, mul_one,
    Function.comp_apply, smul_eq_mul, ← div_eq_inv_mul] at h
  simpa only [one_mul, mul_one, mul_comm] using (div_le_iff₀ hc).mp h

/-- Cycle-factors of a `d`-regular digraph: at least `d ^ n / e ^ n`. This is van der Waerden's
permanent bound for the doubly stochastic matrix `A j i = [G.Adj i j] / d`, whose permanent is the
number of cycle factors divided by `d ^ n`, together with `n ^ n / n! ≤ e ^ n`. -/
private lemma cycleFactors_card_lower_fin {n d : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hd : 0 < d) (hout : ∀ i, G.outDegree i = d) (hin : ∀ j, G.inDegree j = d) :
    (d : ℝ) ^ n / Real.exp (n : ℝ) ≤ G.cycleFactors.card := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Digraph.cycleFactors]
  let A : Matrix (Fin n) (Fin n) ℝ := fun j i => if G.Adj i j then (d : ℝ)⁻¹ else 0
  have hA : A ∈ doublyStochastic ℝ (Fin n) := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun j i => ?_, fun j => ?_, fun i => ?_⟩
    · simp only [A]
      split_ifs <;> positivity
    · simp only [A]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, ← Digraph.inDegree, hin j, nsmul_eq_mul]
      field_simp
    · simp only [A]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        ← Digraph.outDegree, hout i, nsmul_eq_mul]
      field_simp
  have hperm : A.permanent =
      (G.cycleFactors.card : ℝ) * ((d : ℝ)⁻¹) ^ n := by
    simp only [Matrix.permanent, A, Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.mem_univ, true_implies]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    apply congrArg (fun s : Finset (Equiv.Perm (Fin n)) => (s.card : ℝ) * ((d : ℝ)⁻¹) ^ n)
    ext σ
    simp
  have hvdw :=
    MathlibExt.LinearAlgebra.Matrix.VanDerWaerdenWanted.van_der_waerden_permanent hn A hA
  rw [hperm] at hvdw
  have hexp : (n : ℝ) ^ n / n.factorial ≤ Real.exp n :=
    Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg n) n
  have hnpos : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h1 : 1 / Real.exp n ≤ (n.factorial : ℝ) / (n : ℝ) ^ n := by
    rw [div_le_div_iff₀ (Real.exp_pos _) hnpos]
    rw [div_le_iff₀ hfac] at hexp
    linarith
  have hdn : (0 : ℝ) < (d : ℝ) ^ n := by positivity
  calc (d : ℝ) ^ n / Real.exp n = (d : ℝ) ^ n * (1 / Real.exp n) := by ring
    _ ≤ (d : ℝ) ^ n * ((n.factorial : ℝ) / (n : ℝ) ^ n) := by gcongr
    _ ≤ (d : ℝ) ^ n * ((G.cycleFactors.card : ℝ) * ((d : ℝ)⁻¹) ^ n) := by
        gcongr
    _ = G.cycleFactors.card := by
        rw [inv_pow]
        field_simp

private lemma positive_fiber {α β : Type*} [DecidableEq β] {A : Finset α}
    (f : α → β) {x : α} (hx : x ∈ A) :
    0 < ((A.filter (fun y => f y = f x)).card : ℝ) := by
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, by simp [hx]⟩)

private lemma fiber_log_bound {α β : Type*} [DecidableEq β]
    {A : Finset α} (hA : A.Nonempty) (f : α → β) (w : β → ℝ)
    (hw : ∀ b, 0 < w b) :
    (∑ x ∈ A, (Real.log (A.card : ℝ) -
      Real.log ((A.filter (fun y => f y = f x)).card : ℝ) + Real.log (w (f x)))) ≤
      A.card * Real.log (∑ b ∈ A.image f, w b) := by
  classical
  let m : β → ℝ := fun b => (A.filter (fun x => f x = b)).card
  let r : α → ℝ := fun x => w (f x) / m (f x)
  have hm (x : α) (hx : x ∈ A) : 0 < m (f x) := positive_fiber f hx
  have hr (x : α) (hx : x ∈ A) : 0 < r x := div_pos (hw _) (hm x hx)
  have hsum : (∑ x ∈ A, r x) = ∑ b ∈ A.image f, w b := by
    have hfibers := Finset.sum_fiberwise_eq_sum_filter A (A.image f) f r
    rw [Finset.filter_eq_self.mpr (fun x hx => Finset.mem_image_of_mem f hx)] at hfibers
    rw [← hfibers]
    apply Finset.sum_congr rfl
    · intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      have hconst : (∑ y ∈ A.filter (fun y => f y = f x), r y) =
          m (f x) * (w (f x) / m (f x)) := by
        calc
          _ = ∑ _y ∈ A.filter (fun y => f y = f x), w (f x) / m (f x) := by
            apply Finset.sum_congr rfl
            intro y hy
            simp only [r, (Finset.mem_filter.mp hy).2]
          _ = _ := by simp [m]
      rw [hconst]
      exact mul_div_cancel₀ _ (hm x hx).ne'
  have hc : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hwSum : 0 < ∑ b ∈ A.image f, w b :=
    Finset.sum_pos (fun b _ => hw b) (hA.image f)
  have h := log_sum_lower hr hA
  rw [hsum, Real.log_div hwSum.ne' hc.ne'] at h
  have hlog : (∑ x ∈ A, Real.log (r x)) =
      ∑ x ∈ A, (Real.log (w (f x)) - Real.log (m (f x))) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact Real.log_div (hw _).ne' (hm x hx).ne'
  rw [hlog] at h
  have hid : (∑ x ∈ A, (Real.log (A.card : ℝ) -
      Real.log (m (f x)) + Real.log (w (f x)))) =
      A.card * Real.log (A.card : ℝ) +
        ∑ x ∈ A, (Real.log (w (f x)) - Real.log (m (f x))) := by
    calc
      _ = ∑ x ∈ A, (Real.log (A.card : ℝ) +
          (Real.log (w (f x)) - Real.log (m (f x)))) := by
        apply Finset.sum_congr rfl
        intros
        ring
      _ = _ := by simp [Finset.sum_add_distrib]
  change (∑ x ∈ A, (Real.log (A.card : ℝ) - Real.log (m (f x)) +
    Real.log (w (f x)))) ≤ _
  rw [hid]
  linarith

private def Closes {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j, σ.SameCycle i j → τ j ≤ τ i

private lemma transfer_cycle {n : ℕ} {σ π τ : Equiv.Perm (Fin n)} {i : Fin n}
    (hs : Closes σ τ i) (he : ∀ j, τ j < τ i → σ j = π j) :
    ∀ j, σ.SameCycle i j → π.SameCycle i j := by
  intro j hj
  obtain ⟨k, hk⟩ := hj.symm.exists_nat_pow_eq
  have aux : ∀ k : ℕ, ∀ j : Fin n, σ.SameCycle i j → (σ ^ k) j = i → π.SameCycle i j := by
    intro k
    induction k with
    | zero =>
      intro j hj hk
      have hji : j = i := by simpa using hk
      subst j
      exact Equiv.Perm.SameCycle.rfl
    | succ k ih =>
      intro j hj hk
      by_cases hji : j = i
      · subst j; exact Equiv.Perm.SameCycle.rfl
      have hjlt : τ j < τ i := lt_of_le_of_ne (hs j hj) (τ.injective.ne hji)
      have hc : π.SameCycle i (σ j) := by
        apply ih (σ j) (Equiv.Perm.sameCycle_apply_right.mpr hj)
        simpa [pow_succ, Equiv.Perm.mul_apply] using hk
      rw [he j hjlt] at hc
      exact Equiv.Perm.sameCycle_apply_right.mp hc
  exact aux k j hj hk

private lemma closing_value_unique {n : ℕ} {σ π τ : Equiv.Perm (Fin n)} {i : Fin n}
    (hs : Closes σ τ i) (hp : Closes π τ i)
    (he : ∀ j, τ j < τ i → σ j = π j) : σ i = π i := by
  have hc : π.SameCycle i (σ i) := transfer_cycle hs he (σ i)
    (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
  have hb : π.SameCycle i (π.symm (σ i)) := Equiv.Perm.sameCycle_symm_apply_right.mpr hc
  have hle := hp (π.symm (σ i)) hb
  by_cases hbi : π.symm (σ i) = i
  · exact π.symm_apply_eq.mp hbi
  · have hlt : τ (π.symm (σ i)) < τ i := lt_of_le_of_ne hle (τ.injective.ne hbi)
    have heq := he (π.symm (σ i)) hlt
    have hfi : σ (π.symm (σ i)) = σ i := by simpa using heq
    exact False.elim (hbi (σ.injective hfi))

private lemma cycles_eq_closings {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    MetaMathlibExt.cycleQuotientCount σ = (Finset.univ.filter (Closes σ τ)).card := by
  classical
  let f : {i : Fin n // Closes σ τ i} → Quotient (Equiv.Perm.SameCycle.setoid σ) :=
    fun i => Quotient.mk _ i.val
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have hc : σ.SameCycle i.val j.val := Quotient.exact hij
      apply Subtype.ext
      apply τ.injective
      exact le_antisymm (j.property i.val hc.symm) (i.property j.val hc)
    · intro q
      induction q using Quotient.inductionOn with
      | h i =>
        let S : Finset (Fin n) := Finset.univ.filter (σ.SameCycle i)
        have hS : S.Nonempty := ⟨i, by simp [S, Equiv.Perm.SameCycle.rfl]⟩
        obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image S τ hS
        have hc : σ.SameCycle i j := (Finset.mem_filter.mp hj).2
        have hclose : Closes σ τ j := by
          intro k hk
          apply hmax k
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hc.trans hk
        refine ⟨⟨j, hclose⟩, ?_⟩
        exact Quotient.sound hc.symm
  have hcard := Nat.card_congr (Equiv.ofBijective f hf)
  simpa [MetaMathlibExt.cycleQuotientCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using hcard.symm

private lemma marked_fiber_log_bound {α β : Type*} [DecidableEq β]
    {A : Finset α} (hA : A.Nonempty) (f : α → β) (P : α → Prop)
    (T : Finset β) (hT : ∀ x ∈ A, f x ∈ T)
    (hP : ∀ x ∈ A, ∀ y ∈ A, P x → P y → f x = f y) :
    (∑ x ∈ A, (Real.log (A.card : ℝ) -
      Real.log ((A.filter (fun y => f y = f x)).card : ℝ) +
        if P x then Real.log 2 else 0)) ≤
      A.card * Real.log ((T.card : ℝ) + 1) := by
  classical
  let B := (A.filter P).image f
  let w : β → ℝ := fun b => if b ∈ B then 2 else 1
  have hw (b : β) : 0 < w b := by dsimp [w]; split_ifs <;> norm_num
  have hBsub : B ⊆ A.image f := Finset.image_mono _ (Finset.filter_subset _ _)
  have hBcard : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro b hb c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    exact hP x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hmark (x : α) (hx : x ∈ A) : (if P x then Real.log 2 else 0) ≤
      Real.log (w (f x)) := by
    by_cases hpx : P x
    · have hb : f x ∈ B := Finset.mem_image.mpr ⟨x, by simp [hx, hpx], rfl⟩
      simp [w, hb, hpx]
    · simp only [hpx, ite_false]
      exact Real.log_nonneg (by dsimp [w]; split_ifs <;> norm_num)
  have himg : (A.image f).card ≤ T.card := by
    apply Finset.card_le_card
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact hT x hx
  have hwSum : (∑ b ∈ A.image f, w b) = (A.image f).card + B.card := by
    have hw' (b : β) : w b = 1 + (if b ∈ B then (1 : ℝ) else 0) := by
      dsimp [w]; split_ifs <;> norm_num
    simp_rw [hw']
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_boole]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hBsub]
  have hsumle : (∑ b ∈ A.image f, w b) ≤ (T.card : ℝ) + 1 := by
    rw [hwSum]
    exact add_le_add (Nat.cast_le.mpr himg) (by exact_mod_cast hBcard)
  calc
    _ ≤ ∑ x ∈ A, (Real.log (A.card : ℝ) -
        Real.log ((A.filter (fun y => f y = f x)).card : ℝ) + Real.log (w (f x))) :=
      Finset.sum_le_sum (fun x hx => add_le_add_right (hmark x hx) _)
    _ ≤ A.card * Real.log (∑ b ∈ A.image f, w b) := fiber_log_bound hA f w hw
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log
      (Finset.sum_pos (fun b _ => hw b) (hA.image f)) hsumle) (Nat.cast_nonneg _)

private noncomputable def exposureCell {n : ℕ} (C : Finset (Equiv.Perm (Fin n)))
    (τ : Equiv.Perm (Fin n)) (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    Finset (Equiv.Perm (Fin n)) :=
  C.filter (fun π => ∀ j, (τ j : ℕ) < k → π j = σ j)

private noncomputable def available {n : ℕ} (N : Fin n → Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) (i : Fin n) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (N i).filter (fun j => ∀ v, τ v < τ i → σ v ≠ j)

private def exposureKey {n : ℕ} (τ : Equiv.Perm (Fin n)) (k : ℕ)
    (σ : Equiv.Perm (Fin n)) : Fin n → Option (Fin n) :=
  fun j => if (τ j : ℕ) < k then some (σ j) else none

private lemma exposureKey_eq_iff {n : ℕ} {τ σ π : Equiv.Perm (Fin n)} {k : ℕ} :
    exposureKey τ k σ = exposureKey τ k π ↔
      ∀ j, (τ j : ℕ) < k → σ j = π j := by
  constructor
  · intro h j hj
    have := congrFun h j
    simpa [exposureKey, hj] using this
  · intro h
    funext j
    dsimp [exposureKey]
    split_ifs with hj
    · rw [h j hj]
    · rfl

private lemma exposureCell_eq_fiber {n : ℕ} (C : Finset (Equiv.Perm (Fin n)))
    (τ : Equiv.Perm (Fin n)) (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    exposureCell C τ k σ = C.filter (fun π => exposureKey τ k π = exposureKey τ k σ) := by
  ext π
  simp only [exposureCell, Finset.mem_filter, exposureKey_eq_iff]

private lemma cell_eq_of_mem {n : ℕ} {C : Finset (Equiv.Perm (Fin n))}
    {τ σ π : Equiv.Perm (Fin n)} {k : ℕ}
    (h : π ∈ exposureCell C τ k σ) : exposureCell C τ k π = exposureCell C τ k σ := by
  have he := (Finset.mem_filter.mp h).2
  ext ρ
  simp only [exposureCell, Finset.mem_filter]
  constructor <;> rintro ⟨hρ, hρ'⟩ <;> refine ⟨hρ, ?_⟩ <;> intro j hj
  · exact (hρ' j hj).trans (he j hj)
  · exact (hρ' j hj).trans (he j hj).symm

private lemma available_eq_of_early_eq {n : ℕ} {N : Fin n → Finset (Fin n)}
    {τ σ π : Equiv.Perm (Fin n)} {i : Fin n}
    (he : ∀ j, τ j < τ i → σ j = π j) :
    available N τ i σ = available N τ i π := by
  ext j
  simp only [available, Finset.mem_filter]
  constructor <;> rintro ⟨hj, hj'⟩ <;> refine ⟨hj, ?_⟩ <;> intro v hv
  · rw [← he v hv]; exact hj' v hv
  · rw [he v hv]; exact hj' v hv

private lemma cell_succ_eq_filter {n : ℕ} {C : Finset (Equiv.Perm (Fin n))}
    {τ σ π : Equiv.Perm (Fin n)} {i : Fin n}
    (hπ : π ∈ exposureCell C τ (τ i).val σ) :
    exposureCell C τ ((τ i).val + 1) π =
      (exposureCell C τ (τ i).val σ).filter (fun ρ => ρ i = π i) := by
  have he := (Finset.mem_filter.mp hπ).2
  ext ρ
  simp only [exposureCell, Finset.mem_filter]
  constructor
  · rintro ⟨hρ, hρ'⟩
    refine ⟨⟨hρ, fun j hj => (hρ' j (by omega)).trans (he j hj)⟩,
      hρ' i (by omega)⟩
  · rintro ⟨⟨hρ, hρ'⟩, hρi⟩
    refine ⟨hρ, ?_⟩
    intro j hj
    by_cases hij : j = i
    · subst j; exact hρi
    · have hval : (τ j).val ≠ (τ i).val := by
        intro h
        exact hij (τ.injective (Fin.ext h))
      have hjlt : (τ j).val < (τ i).val := by omega
      exact (hρ' j hjlt).trans (he j hjlt).symm

private lemma cell_exposure_bound {n : ℕ} {N : Fin n → Finset (Fin n)}
    {C : Finset (Equiv.Perm (Fin n))}
    (hC : ∀ σ ∈ C, ∀ j, σ j ∈ N j)
    (τ : Equiv.Perm (Fin n)) (i : Fin n) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ C) :
    (∑ π ∈ exposureCell C τ (τ i).val σ,
      (Real.log ((exposureCell C τ (τ i).val π).card : ℝ) -
      Real.log ((exposureCell C τ ((τ i).val + 1) π).card : ℝ) +
        if Closes π τ i then Real.log 2 else 0)) ≤
      ∑ π ∈ exposureCell C τ (τ i).val σ,
        Real.log ((available N τ i π).card + 1 : ℝ) := by
  let A := exposureCell C τ (τ i).val σ
  have hA : A.Nonempty := ⟨σ, by simp [A, exposureCell, hσ]⟩
  have he (π : Equiv.Perm (Fin n)) (hπ : π ∈ A) :
      ∀ j, τ j < τ i → π j = σ j := (Finset.mem_filter.mp hπ).2
  have hb := marked_fiber_log_bound hA (fun π => π i) (fun π => Closes π τ i)
    (available N τ i σ) (fun π hπ => by
      refine Finset.mem_filter.mpr ⟨hC π (Finset.mem_filter.mp hπ).1 i, ?_⟩
      intro v hv hvi
      have hneq : π v ≠ π i := by
        intro heq
        exact (ne_of_lt hv) (congrArg τ (π.injective heq))
      exact hneq ((he π hπ v hv).trans hvi))
    (fun π hπ ρ hρ hpc hrc => closing_value_unique hpc hrc
      (fun j hj => (he π hπ j hj).trans (he ρ hρ j hj).symm))
  have hleft : (∑ π ∈ A, (Real.log (A.card : ℝ) -
      Real.log ((A.filter (fun ρ => ρ i = π i)).card : ℝ) +
        if Closes π τ i then Real.log 2 else 0)) =
      ∑ π ∈ A, (Real.log ((exposureCell C τ (τ i).val π).card : ℝ) -
        Real.log ((exposureCell C τ ((τ i).val + 1) π).card : ℝ) +
          if Closes π τ i then Real.log 2 else 0) := by
    apply Finset.sum_congr rfl
    intro π hπ
    rw [cell_eq_of_mem hπ, cell_succ_eq_filter hπ]
  rw [hleft] at hb
  have hright : (∑ π ∈ A, Real.log ((available N τ i π).card + 1 : ℝ)) =
      A.card * Real.log ((available N τ i σ).card + 1 : ℝ) := by
    calc
      _ = ∑ _π ∈ A, Real.log ((available N τ i σ).card + 1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro π hπ
        rw [available_eq_of_early_eq (he π hπ)]
      _ = _ := by simp
  rw [hright]
  exact hb

private lemma exposure_step_bound {n : ℕ} {N : Fin n → Finset (Fin n)}
    {C : Finset (Equiv.Perm (Fin n))}
    (hC : ∀ σ ∈ C, ∀ j, σ j ∈ N j)
    (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    (∑ π ∈ C, (Real.log ((exposureCell C τ (τ i).val π).card : ℝ) -
      Real.log ((exposureCell C τ ((τ i).val + 1) π).card : ℝ) +
        if Closes π τ i then Real.log 2 else 0)) ≤
      ∑ π ∈ C, Real.log ((available N τ i π).card + 1 : ℝ) := by
  rw [← Finset.sum_fiberwise C (exposureKey τ (τ i).val)
      (fun π => (Real.log ((exposureCell C τ (τ i).val π).card : ℝ) -
        Real.log ((exposureCell C τ ((τ i).val + 1) π).card : ℝ) +
          if Closes π τ i then Real.log 2 else 0)),
    ← Finset.sum_fiberwise C (exposureKey τ (τ i).val)
      (fun π => Real.log ((available N τ i π).card + 1 : ℝ))]
  apply Finset.sum_le_sum
  intro b _
  by_cases h : (C.filter (fun π => exposureKey τ (τ i).val π = b)).Nonempty
  · obtain ⟨σ, hσ⟩ := h
    have he := (Finset.mem_filter.mp hσ).2
    rw [← he, ← exposureCell_eq_fiber]
    exact cell_exposure_bound hC τ i (Finset.mem_filter.mp hσ).1
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

private lemma exposure_cell_endpoints {n : ℕ} {C : Finset (Equiv.Perm (Fin n))}
    (τ : Equiv.Perm (Fin n)) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ C) :
    exposureCell C τ 0 σ = C ∧ exposureCell C τ n σ = {σ} := by
  constructor
  · simp [exposureCell]
  · ext π
    simp only [exposureCell, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hπ, he⟩
      exact Equiv.Perm.ext (fun j => he j (τ j).isLt)
    · rintro rfl
      exact ⟨hσ, fun _ _ => rfl⟩

private lemma exposure_telescope {n : ℕ} {C : Finset (Equiv.Perm (Fin n))}
    (τ : Equiv.Perm (Fin n)) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ C) :
    (∑ i : Fin n, (Real.log ((exposureCell C τ (τ i).val σ).card : ℝ) -
      Real.log ((exposureCell C τ ((τ i).val + 1) σ).card : ℝ))) =
        Real.log (C.card : ℝ) := by
  rw [Equiv.sum_comp τ (fun t : Fin n =>
    Real.log ((exposureCell C τ t.val σ).card : ℝ) -
      Real.log ((exposureCell C τ (t.val + 1) σ).card : ℝ)),
    Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      Real.log ((exposureCell C τ k σ).card : ℝ) -
        Real.log ((exposureCell C τ (k + 1) σ).card : ℝ))]
  rw [Finset.sum_range_sub']
  rw [(exposure_cell_endpoints τ hσ).1, (exposure_cell_endpoints τ hσ).2]
  simp

private lemma exposure_total_bound {n : ℕ} {N : Fin n → Finset (Fin n)}
    {C : Finset (Equiv.Perm (Fin n))}
    (hC : ∀ σ ∈ C, ∀ j, σ j ∈ N j)
    (τ : Equiv.Perm (Fin n)) :
    C.card * Real.log (C.card : ℝ) + (∑ σ ∈ C, (MetaMathlibExt.cycleQuotientCount σ : ℝ)) * Real.log 2 ≤
      ∑ σ ∈ C, ∑ i : Fin n, Real.log ((available N τ i σ).card + 1 : ℝ) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => exposure_step_bound hC τ i)
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i σ =>
    Real.log ((available N τ i σ).card + 1 : ℝ))] at h
  have he (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ C) :
      (∑ i : Fin n, (Real.log ((exposureCell C τ (τ i).val σ).card : ℝ) -
        Real.log ((exposureCell C τ ((τ i).val + 1) σ).card : ℝ) +
          if Closes σ τ i then Real.log 2 else 0)) =
      Real.log (C.card : ℝ) + (MetaMathlibExt.cycleQuotientCount σ : ℝ) * Real.log 2 := by
    rw [Finset.sum_add_distrib, exposure_telescope τ hσ, cycles_eq_closings σ τ]
    congr 1
    rw [← Finset.sum_filter]
    simp
  have hleft := Finset.sum_congr rfl he
  rw [hleft] at h
  simpa [Finset.sum_add_distrib, ← Finset.sum_mul] using h

private noncomputable def remainingRank {n : ℕ} (S : Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (S.filter (fun j => τ i ≤ τ j)).card

private lemma rank_card_image {n : ℕ} (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    remainingRank S τ i = ((S.image τ).filter (fun j => τ i ≤ j)).card := by
  have he : (S.filter (fun j => τ i ≤ τ j)).image τ =
      (S.image τ).filter (fun j => τ i ≤ j) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨hv, hvi⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, hvi⟩
    · rintro ⟨⟨v, hv, rfl⟩, hvi⟩
      exact ⟨v, ⟨hv, hvi⟩, rfl⟩
  rw [remainingRank, ← he, Finset.card_image_of_injective _ τ.injective]

private lemma rank_sum_for_order {n : ℕ} (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n))
    (g : ℕ → ℝ) :
    (∑ i ∈ S, g (remainingRank S τ i)) = ∑ k : Fin S.card, g (k.val + 1) := by
  let T := S.image τ
  have hT : T.card = S.card := Finset.card_image_of_injective _ τ.injective
  let e := T.orderIsoOfFin hT
  have hrank (k : Fin S.card) :
      (T.filter (fun j => (e k).val ≤ j)).card = S.card - k.val := by
    have hb : (Finset.Ici k).card = (T.filter (fun j => (e k).val ≤ j)).card := by
      apply Finset.card_bij (fun l _ => (e l).val)
      · intro l hl
        exact Finset.mem_filter.mpr ⟨(e l).property, e.monotone (Finset.mem_Ici.mp hl)⟩
      · intro l hl m hm he
        exact e.injective (Subtype.ext he)
      · intro j hj
        refine ⟨e.symm ⟨j, (Finset.mem_filter.mp hj).1⟩, ?_, ?_⟩
        · apply Finset.mem_Ici.mpr
          simpa only [OrderIso.symm_apply_apply] using e.symm.monotone
            (show e k ≤ ⟨j, (Finset.mem_filter.mp hj).1⟩ from (Finset.mem_filter.mp hj).2)
        · simp
    rw [← hb, Fin.card_Ici]
  have h1 : (∑ i ∈ S, g (remainingRank S τ i)) =
      ∑ j ∈ T, g ((T.filter (fun l => j ≤ l)).card) := by
    simp_rw [rank_card_image]
    rw [Finset.sum_image (fun a _ b _ h => τ.injective h)]
  have h2 : (∑ j ∈ T, g ((T.filter (fun l => j ≤ l)).card)) =
      ∑ k : Fin S.card, g (S.card - k.val) := by
    rw [← Finset.sum_coe_sort]
    rw [← Equiv.sum_comp e.toEquiv]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg g (hrank k)
  rw [h1, h2]
  have he : (∑ k : Fin S.card, g (S.card - k.val)) =
      ∑ k : Fin S.card, g ((Fin.revPerm k).val + 1) := by
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [he]
  exact Equiv.sum_comp Fin.revPerm (fun k : Fin S.card => g (k.val + 1))

private lemma swap_preserves_finset {n : ℕ} {S : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ S) (hj : j ∈ S) : S.image (Equiv.swap i j) = S := by
  ext k
  constructor
  · rintro hk
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
    by_cases hli : l = i
    · subst l; simpa using hj
    by_cases hlj : l = j
    · subst l; simpa using hi
    simpa [Equiv.swap_apply_of_ne_of_ne hli hlj] using hl
  · intro hk
    apply Finset.mem_image.mpr
    refine ⟨Equiv.swap i j k, ?_, by simp⟩
    by_cases hki : k = i
    · subst k; simpa using hj
    by_cases hkj : k = j
    · subst k; simpa using hi
    simpa [Equiv.swap_apply_of_ne_of_ne hki hkj] using hk

private lemma rank_swap {n : ℕ} {S : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ S) (hj : j ∈ S) (τ : Equiv.Perm (Fin n)) :
    remainingRank S (τ * Equiv.swap i j) i = remainingRank S τ j := by
  rw [rank_card_image, rank_card_image]
  have him : S.image (τ * Equiv.swap i j) = S.image τ := by
    rw [show (τ * Equiv.swap i j : Equiv.Perm (Fin n)) =
      (Equiv.swap i j).trans τ from rfl]
    change S.image (τ ∘ Equiv.swap i j) = S.image τ
    rw [← Finset.image_image, swap_preserves_finset hi hj]
  rw [him]
  simp

private lemma rank_sum_permutations {n : ℕ} {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) (g : ℕ → ℝ) :
    (S.card : ℝ) * (∑ τ : Equiv.Perm (Fin n), g (remainingRank S τ i)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ k : Fin S.card, g (k.val + 1) := by
  have hsame (j : Fin n) (hj : j ∈ S) :
      (∑ τ : Equiv.Perm (Fin n), g (remainingRank S τ i)) =
        ∑ τ : Equiv.Perm (Fin n), g (remainingRank S τ j) := by
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j))
      (fun τ : Equiv.Perm (Fin n) => g (remainingRank S τ i))]
    apply Finset.sum_congr rfl
    intro τ _
    exact congrArg g (rank_swap hi hj τ)
  calc
    _ = ∑ _j ∈ S, ∑ τ : Equiv.Perm (Fin n), g (remainingRank S τ i) := by simp
    _ = ∑ j ∈ S, ∑ τ : Equiv.Perm (Fin n), g (remainingRank S τ j) :=
      Finset.sum_congr rfl (fun j hj => hsame j hj)
    _ = ∑ τ : Equiv.Perm (Fin n), ∑ j ∈ S, g (remainingRank S τ j) := Finset.sum_comm
    _ = _ := by simp_rw [rank_sum_for_order]; simp

private lemma available_card_eq_rank {n : ℕ} (N : Fin n → Finset (Fin n))
    (τ σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (available N τ i σ).card = remainingRank ((N i).image σ.symm) τ i := by
  have he : (available N τ i σ).image σ.symm =
      ((N i).image σ.symm).filter (fun j => τ i ≤ τ j) := by
    ext j
    simp only [available, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨hv, hv'⟩, rfl⟩
      refine ⟨⟨v, hv, rfl⟩, ?_⟩
      by_contra h
      have := hv' (σ.symm v) (lt_of_not_ge h)
      exact this (σ.apply_symm_apply v)
    · rintro ⟨⟨v, hv, rfl⟩, hle⟩
      refine ⟨v, ⟨hv, ?_⟩, rfl⟩
      intro j hj hσj
      have heq : j = σ.symm v := σ.eq_symm_apply.mpr hσj
      subst j
      exact (not_lt_of_ge hle) hj
  rw [remainingRank, ← he, Finset.card_image_of_injective _ σ.symm.injective]

private lemma averaged_available {n d : ℕ} {N : Fin n → Finset (Fin n)}
    (hr : ∀ i, (N i).card = d) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ i ∈ N i) (i : Fin n) :
    (d : ℝ) * (∑ τ : Equiv.Perm (Fin n), Real.log ((available N τ i σ).card + 1 : ℝ)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        ∑ k : Fin d, Real.log ((k.val : ℝ) + 2) := by
  let S := (N i).image σ.symm
  have hScard : S.card = d := by rw [Finset.card_image_of_injective _ σ.symm.injective, hr]
  have hi : i ∈ S := Finset.mem_image.mpr ⟨σ i, hσ i, σ.symm_apply_apply i⟩
  have h := rank_sum_permutations hi (fun k => Real.log ((k : ℝ) + 1))
  change (S.card : ℝ) * (∑ τ : Equiv.Perm (Fin n), Real.log
    ((remainingRank ((N i).image σ.symm) τ i : ℝ) + 1)) = _ at h
  simp_rw [← available_card_eq_rank N _ σ i] at h
  rw [hScard] at h
  simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h

private lemma averaged_exposure_bound {n d : ℕ} {N : Fin n → Finset (Fin n)}
    (hr : ∀ i, (N i).card = d)
    {C : Finset (Equiv.Perm (Fin n))} (hC : ∀ σ ∈ C, ∀ i, σ i ∈ N i) :
    (d : ℝ) * (C.card * Real.log (C.card : ℝ) +
        (∑ σ ∈ C, (MetaMathlibExt.cycleQuotientCount σ : ℝ)) * Real.log 2) ≤
      C.card * (n : ℝ) * ∑ k : Fin d, Real.log ((k.val : ℝ) + 2) := by
  let m : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let T : ℝ := ∑ k : Fin d, Real.log ((k.val : ℝ) + 2)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have h := Finset.sum_le_sum (s := Finset.univ) (fun τ _ => exposure_total_bound hC τ)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hR : (d : ℝ) *
      (∑ τ : Equiv.Perm (Fin n), ∑ σ ∈ C, ∑ i : Fin n,
        Real.log ((available N τ i σ).card + 1 : ℝ)) = m * (C.card * (n : ℝ) * T) := by
    calc
      _ = d * (∑ σ ∈ C, ∑ i : Fin n, ∑ τ : Equiv.Perm (Fin n),
          Real.log ((available N τ i σ).card + 1 : ℝ)) := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro σ hσ
        rw [Finset.sum_comm]
      _ = ∑ _σ ∈ C, ∑ _i : Fin n, m * T := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ hσ
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact averaged_available hr σ (hC σ hσ) i
      _ = _ := by simp; ring
  have hmul := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)
  rw [hR] at hmul
  apply (mul_le_mul_iff_right₀ hm).mp
  convert hmul using 1
  dsimp [m, T]
  ring

private lemma shifted_log_sum_le (d : ℕ) :
    (∑ k ∈ Finset.range d, Real.log ((k : ℝ) + 2)) ≤
      ((d : ℝ) + 2) * Real.log ((d : ℝ) + 1) - d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ha : 0 < (d : ℝ) + 1 := by positivity
    have hb : 0 < (d : ℝ) + 2 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hb.le
    simp only [mul_sub, mul_div_cancel₀ _ hb.ne', mul_one] at hm
    rw [Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    nlinarith

private lemma shifted_log_deficit_le {d : ℕ} (hd : 2 ≤ d) :
    (∑ k : Fin d, Real.log ((k.val : ℝ) + 2)) -
        (d : ℝ) * Real.log d + d ≤ 8 * Real.log d := by
  have hd2 : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
  have hd0 : 0 < (d : ℝ) := lt_of_lt_of_le (by norm_num) hd2
  have hd1 : 1 ≤ (d : ℝ) := by linarith
  have hsum := shifted_log_sum_le d
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => Real.log ((k : ℝ) + 2))] at hsum
  have hincr := Real.log_le_sub_one_of_pos (div_pos (show 0 < (d : ℝ) + 1 by positivity) hd0)
  rw [Real.log_div (by positivity) hd0.ne'] at hincr
  have hincrmul := mul_le_mul_of_nonneg_left hincr hd0.le
  simp only [mul_sub, mul_div_cancel₀ _ hd0.ne', mul_one] at hincrmul
  have hlog : Real.log ((d : ℝ) + 1) ≤ Real.log d + 1 := by
    have hL : Real.log d ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_le_log hd0 (by linarith)
    nlinarith
  have hlog2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at this
    linarith
  have hlogd : Real.log 2 ≤ Real.log (d : ℝ) :=
    Real.log_le_log (by norm_num) hd2
  nlinarith

private lemma log_matching_count_lower {n d : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hd : 0 < d) (hout : ∀ i, G.outDegree i = d) (hin : ∀ j, G.inDegree j = d) :
    0 < (G.cycleFactors.card : ℝ) ∧
      (n : ℝ) * Real.log d - n ≤ Real.log (G.cycleFactors.card : ℝ) := by
  have h := cycleFactors_card_lower_fin G hd hout hin
  have hpos : 0 < (d : ℝ) ^ n / Real.exp (n : ℝ) := by
    exact div_pos (pow_pos (Nat.cast_pos.mpr hd) _) (Real.exp_pos _)
  refine ⟨hpos.trans_le h, ?_⟩
  have hlog := Real.log_le_log hpos h
  simpa [Real.log_div (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')) (Real.exp_ne_zero _),
    Real.log_pow, Real.log_exp] using hlog

private theorem expectedCycles_le_eight_fin {n d : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (hd : 2 ≤ d)
    (hout : ∀ v, G.outDegree v = d) (hin : ∀ v, G.inDegree v = d) :
    G.expectedCycles ≤ 8 * ((n : ℝ) * Real.logb 2 d / d) := by
  classical
  let N : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (G.Adj i)
  have hrow (i : Fin n) : (N i).card = d := hout i
  let C := G.cycleFactors
  let c : ℝ := C.card
  let Z : ℝ := ∑ σ ∈ C, (MetaMathlibExt.cycleQuotientCount σ : ℝ)
  let T : ℝ := ∑ k : Fin d, Real.log ((k.val : ℝ) + 2)
  have hd0 : 0 < d := by omega
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd0
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : ∀ σ ∈ C, ∀ i, σ i ∈ N i := by
    intro σ hσ i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_cycleFactors.mp hσ i⟩
  have hb := averaged_exposure_bound hrow hC
  change (d : ℝ) * (c * Real.log c + Z * Real.log 2) ≤ c * (n : ℝ) * T at hb
  have hp := log_matching_count_lower G hd0 hout hin
  change 0 < c ∧ (n : ℝ) * Real.log d - n ≤ Real.log c at hp
  have hdef := shifted_log_deficit_le hd
  change T - (d : ℝ) * Real.log d + d ≤ 8 * Real.log d at hdef
  have hlogmul := mul_le_mul_of_nonneg_left hp.2 (show 0 ≤ (d : ℝ) * c from
    mul_nonneg hdR.le hp.1.le)
  have hdefmul := mul_le_mul_of_nonneg_left hdef (show 0 ≤ c * (n : ℝ) from
    mul_nonneg hp.1.le (Nat.cast_nonneg _))
  have hz : (d : ℝ) * Z * Real.log 2 ≤ 8 * c * (n : ℝ) * Real.log d := by
    nlinarith [hlogmul, hdefmul]
  rw [expectedCycles_eq_sum_div_card]
  change Z / c ≤ 8 * ((n : ℝ) * Real.logb 2 d / d)
  rw [Real.logb]
  apply (div_le_iff₀ hp.1).mpr
  have he : 8 * ((n : ℝ) * (Real.log d / Real.log 2) / d) * c =
      (8 * c * (n : ℝ) * Real.log d) / (Real.log 2 * d) := by ring
  rw [he]
  apply (le_div_iff₀ (mul_pos hl2 hdR)).mpr
  nlinarith [hz]

private def relabel {V W : Type*} (G : Digraph V) (e : V ≃ W) : Digraph W :=
  ⟨fun i j => G.Adj (e.symm i) (e.symm j)⟩

private theorem outDegree_relabel {V W : Type*} [Fintype V] [Fintype W]
    (G : Digraph V) [DecidableRel G.Adj] (e : V ≃ W) (i : W) :
    (relabel G e).outDegree i = G.outDegree (e.symm i) := by
  unfold Digraph.outDegree
  apply Finset.card_bijective e.symm e.symm.bijective
  intro v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private theorem inDegree_relabel {V W : Type*} [Fintype V] [Fintype W]
    (G : Digraph V) [DecidableRel G.Adj] (e : V ≃ W) (j : W) :
    (relabel G e).inDegree j = G.inDegree (e.symm j) := by
  unfold Digraph.inDegree
  apply Finset.card_bijective e.symm e.symm.bijective
  intro v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private theorem map_cycleFactors {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : Digraph V) [DecidableRel G.Adj] (e : V ≃ W) :
    G.cycleFactors.map e.permCongr.toEmbedding = (relabel G e).cycleFactors := by
  ext σ
  simp only [Finset.mem_map_equiv, mem_cycleFactors, Equiv.permCongr_symm_apply]
  change (∀ v, G.Adj v (e.symm (σ (e v)))) ↔ ∀ w, G.Adj (e.symm w) (e.symm (σ w))
  constructor
  · intro h w
    simpa only [Equiv.apply_symm_apply] using h (e.symm w)
  · intro h v
    simpa only [Equiv.symm_apply_apply] using h (e v)

private theorem cycleFactors_card_relabel {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : Digraph V) [DecidableRel G.Adj] (e : V ≃ W) :
    (relabel G e).cycleFactors.card = G.cycleFactors.card := by
  rw [← map_cycleFactors G e, Finset.card_map]

private theorem cycleQuotientCount_permCongr {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (σ : Equiv.Perm V) :
    MetaMathlibExt.cycleQuotientCount (e.permCongr σ) = MetaMathlibExt.cycleQuotientCount σ := by
  unfold MetaMathlibExt.cycleQuotientCount
  apply Eq.symm
  apply Nat.card_congr
  refine Quotient.congr e (fun x y => ?_)
  change (∃ k : ℤ, (σ ^ k) x = y) ↔ ∃ k : ℤ, ((e.permCongr σ) ^ k) (e x) = e y
  have hpow (k : ℤ) : (e.permCongr σ) ^ k = e.permCongr (σ ^ k) :=
    (map_zpow e.permCongrHom σ k).symm
  simp only [hpow, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]

private theorem expectedCycles_relabel {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : Digraph V) [DecidableRel G.Adj] (e : V ≃ W) :
    (relabel G e).expectedCycles = G.expectedCycles := by
  rw [expectedCycles_eq_sum_div_card, expectedCycles_eq_sum_div_card, ← map_cycleFactors G e,
    Finset.card_map, Finset.sum_map]
  simp only [Equiv.toEmbedding_apply, cycleQuotientCount_permCongr]

end

/-- A `d`-regular digraph with `d > 0` has at least `d ^ n / exp n` cycle factors, where `n`
is the number of vertices. The lower bound follows from the van der Waerden permanent bound. -/
theorem pow_div_exp_le_card_cycleFactors {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : Digraph V) [DecidableRel G.Adj] (hd : 0 < d) (hout : ∀ v, G.outDegree v = d) (hin : ∀ v, G.inDegree v = d) :
    (d : ℝ) ^ Fintype.card V / Real.exp (Fintype.card V : ℝ) ≤ G.cycleFactors.card := by
  classical
  let e := Fintype.equivFin V
  rw [← cycleFactors_card_relabel G e]
  exact cycleFactors_card_lower_fin (relabel G e) hd
    (fun i => (outDegree_relabel G e i).trans (hout (e.symm i)))
    (fun j => (inDegree_relabel G e j).trans (hin (e.symm j)))

/-- A finite digraph of positive constant indegree and outdegree has a cycle factor. -/
theorem cycleFactors_nonempty {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : Digraph V) [DecidableRel G.Adj] (hd : 0 < d) (hout : ∀ v, G.outDegree v = d) (hin : ∀ v, G.inDegree v = d) :
    G.cycleFactors.Nonempty := by
  apply Finset.card_pos.mp
  exact Nat.cast_pos.mp ((div_pos (pow_pos (Nat.cast_pos.mpr hd) _) (Real.exp_pos _)).trans_le
    (G.pow_div_exp_le_card_cycleFactors hd hout hin))

/-- For `d ≥ 2`, the expected number of cycles of a uniformly chosen cycle factor of a digraph
on `n` vertices with indegree and outdegree `d` at every vertex is at most `8 n log₂ d / d`. -/
theorem expectedCycles_le_eight {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : Digraph V) [DecidableRel G.Adj] (hd : 2 ≤ d) (hout : ∀ v, G.outDegree v = d) (hin : ∀ v, G.inDegree v = d) :
    G.expectedCycles ≤ 8 * ((Fintype.card V : ℝ) * Real.logb 2 d / d) := by
  classical
  let e := Fintype.equivFin V
  rw [← expectedCycles_relabel G e]
  exact expectedCycles_le_eight_fin (relabel G e) hd
    (fun i => (outDegree_relabel G e i).trans (hout (e.symm i)))
    (fun j => (inDegree_relabel G e j).trans (hin (e.symm j)))

end Digraph
