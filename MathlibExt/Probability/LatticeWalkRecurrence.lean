/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.IdentDistribIndep
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Return criterion and Green sum for a lattice walk

The proof splits paths with finitely many visits according to their last visit. At any
deterministic index, the last-visit probability factors as the return mass times the same
escape probability. Countable additivity and the first Borel–Cantelli lemma give both regimes.
No assumption about the span of the steps, centering, or moments is used.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory.LatticeWalk

variable {Ω : Type*} {d : ℕ}

/-- **Position of a lattice walk started at the origin.** At time $n$ the walk is the sum of
the first $n$ steps in $\mathbb Z^d$, with the empty sum at time zero.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., [§5.4, p. 287](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=295). -/
@[expose] public def position (X : ℕ → Ω → Fin d → ℤ) (n : ℕ) (ω : Ω) : Fin d → ℤ :=
  ∑ i ∈ Finset.range n, X i ω

private lemma position_add (X : ℕ → Ω → Fin d → ℤ) (n k : ℕ) (ω : Ω) :
    position X (n + k) ω = position X n ω + position (fun i ↦ X (n + i)) k ω :=
  Finset.sum_range_add _ _ _

private def escape (x : ℕ → Fin d → ℤ) : Prop := ∀ k : ℕ, (∑ i ∈ Finset.range (k + 1), x i) ≠ 0

private lemma measurable_escape : MeasurableSet {x : ℕ → Fin d → ℤ | escape x} := by
  have he : {x : ℕ → Fin d → ℤ | escape x} = ⋂ k : ℕ,
      {x : ℕ → Fin d → ℤ | (∑ i ∈ Finset.range (k + 1), x i) ≠ 0} := by ext; simp [escape]
  rw [he]; apply MeasurableSet.iInter; intro k
  exact (measurableSet_eq_fun (Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i)
    measurable_const).compl

private def lastAt (X : ℕ → Ω → Fin d → ℤ) (n : ℕ) : Set Ω :=
  {ω | position X n ω = 0 ∧ ∀ j > n, position X j ω ≠ 0}

private lemma last_split (X : ℕ → Ω → Fin d → ℤ) (n : ℕ) : lastAt X n =
    {ω | position X n ω = 0} ∩ {ω | escape (fun i ↦ X (n + i) ω)} := by
  ext ω
  change (_ ∧ _) ↔ _ ∧ _
  apply and_congr_right; intro hz
  constructor
  · intro hl k
    have h := hl (n + (k + 1)) (by omega)
    rw [position_add, hz, zero_add] at h
    exact h
  · intro he j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = n + (k + 1) := ⟨j - (n + 1), by omega⟩
    rw [position_add, hz, zero_add]
    exact he k

private lemma last_disjoint (X : ℕ → Ω → Fin d → ℤ) :
    Pairwise (fun i j ↦ Disjoint (lastAt X i) (lastAt X j)) := by
  intro n j hne
  refine Set.disjoint_left.2 fun ω hn hj ↦ ?_
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hn.2 j h) hj.1
  · exact (hj.2 n h) hn.1

private lemma last_union (X : ℕ → Ω → Fin d → ℤ) :
    (⋃ n, lastAt X n) = {ω | ∃ᶠ n in atTop, position X n ω = 0}ᶜ := by
  classical
  ext ω; simp only [mem_iUnion, mem_compl_iff, mem_ofPred_eq, frequently_atTop, not_forall,
    not_exists, not_and]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, fun j hj ↦ hn.2 j (by omega)⟩
  · rintro ⟨b, hb⟩
    let pred := fun k ↦ position X k ω = 0
    have hzero : pred 0 := by simp [pred, position]
    refine ⟨Nat.findGreatest pred b, Nat.findGreatest_spec b.zero_le hzero, ?_⟩
    intro j hj hz
    by_cases h : j ≤ b
    · exact hj.not_ge (Nat.le_findGreatest h hz)
    · exact hb j (by omega) hz

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma last_prob (X : ℕ → Ω → Fin d → ℤ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) :
    P (lastAt X n) = P {ω | position X n ω = 0} * P {ω | escape (fun i ↦ X i ω)} := by
  let M (i : ℕ) := MeasurableSpace.comap (X i) inferInstance
  have hp : Measurable[⨆ i ∈ Iio n, M i] (position X n) := by
    refine Finset.measurable_fun_sum _ fun i hi ↦ ?_
    exact (comap_measurable (X i)).mono (le_biSup M (show i ∈ Iio n from Finset.mem_range.1 hi))
      le_rfl
  have ht : Measurable[⨆ i ∈ Ici n, M i] (fun ω i ↦ X (n + i) ω) := by
    let : MeasurableSpace Ω := ⨆ i ∈ Ici n, M i
    refine measurable_pi_iff.2 fun i ↦ (comap_measurable _).mono ?_ le_rfl
    exact le_biSup M (show n + i ∈ Ici n from Nat.le_add_right n i)
  have hind := indep_iSup_of_disjoint (fun i ↦ (hm i).comap_le) hi
    (Set.Iio_disjoint_Ici (le_refl n))
  have hs : IndepSet {ω | position X n ω = 0} {ω | escape (fun i ↦ X (n + i) ω)} P :=
    hind.indepSet_of_measurableSet (hp (measurableSet_singleton 0)) (ht measurable_escape)
  rw [last_split, hs.measure_inter_eq_mul]
  exact congrArg (P {ω | position X n ω = 0} * ·) <|
    (IdentDistrib.pi (fun i ↦ (hid (n + i)).trans (hid i).symm)
      (hi.precomp (add_right_injective n)) hi).measure_mem_eq measurable_escape

/-- **Probability of a last visit to the origin at a specified time.** For a lattice walk with
i.i.d. steps, the probability of visiting zero at index $n$ and never afterwards equals the
mass at zero at $n$ times the probability of never making a positive return from zero.

Source: Lawler and Limic, *Random Walk: A Modern Introduction*, [§4.6, Proposition 4.6.4 and its proof, p. 99](https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=99),
for the last-exit decomposition. The fixed-index identity here uses arbitrary i.i.d. lattice
steps and no killing or transience hypothesis. -/
public theorem last_exit_probability (X : ℕ → Ω → Fin d → ℤ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) :
    let S := position X
    let τ := hittingAfter S {0} 1
    P {ω | S n ω = 0 ∧ ∀ j > n, S j ω ≠ 0} = P {ω | S n ω = 0} * (1 - P {ω | τ ω < ⊤}) := by
  intro S τ
  let ρ := P {ω | τ ω < ⊤}
  let B := {ω | escape (fun i ↦ X i ω)}
  have hB : MeasurableSet B := (measurable_pi_iff.2 hm) measurable_escape
  have hreturn : {ω | τ ω < ⊤} = Bᶜ := by
    ext ω
    change hittingAfter S {0} 1 ω < ⊤ ↔ ¬ escape (fun i ↦ X i ω)
    rw [lt_top_iff_ne_top, ne_eq, hittingAfter_eq_top_iff]
    apply not_congr; constructor
    · intro h k; exact h (k + 1) (by omega)
    · intro h j hj; obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩; exact h k
  have hesc : P B = 1 - ρ := by
    simpa only [ρ, hreturn, compl_compl, measure_univ] using
      (measure_compl (μ := P) hB.compl (measure_ne_top _ _))
  exact (last_prob X hm hi hid n).trans (congrArg (P {ω | S n ω = 0} * ·) hesc)

/-- **Recurrence criterion and Green sum for a lattice random walk.** For an i.i.d. walk on
$\mathbb Z^d$ started at zero, write $\rho=P(\tau<\infty)$ for the probability of a strictly
positive return, and $G=\sum_{n\ge0}P(S_n=0)$. Then $\rho=1$, almost-sure infinitely many
visits to zero, and $G=\infty$ are equivalent. If $\rho<1$, the walk visits zero only finitely
often almost surely. In both cases the expected number of visits, counting the initial visit,
is $G=1/(1-\rho)$ in the extended nonnegative reals.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., [§5.4, Theorem 5.4.3 and its proof, p. 289](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=297). -/
public theorem recurrence_criterion (X : ℕ → Ω → Fin d → ℤ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    let S := position X
    let τ := hittingAfter S {0} 1
    let ρ := P {ω | τ ω < ⊤}
    let I := {ω | ∃ᶠ n in atTop, S n ω = 0}
    let G := ∑' n, P {ω | S n ω = 0}
    (ρ = 1 ↔ P I = 1) ∧ (P I = 1 ↔ G = ⊤) ∧ (ρ < 1 → P I = 0) ∧
      G = (1 - ρ)⁻¹ ∧ (∫⁻ ω, ∑' n, ({x | S n x = 0} : Set Ω).indicator 1 ω ∂P) = G := by
  classical
  intro S τ ρ I G
  have hS (n) : Measurable (S n) := Finset.measurable_fun_sum _ fun i _ ↦ hm i
  have hA (n) : MeasurableSet {ω | S n ω = 0} := (hS n) (measurableSet_singleton 0)
  have hρ : ρ ≤ 1 := prob_le_one
  have hL (n) : MeasurableSet (lastAt X n) := by
    rw [last_split]; exact (hA n).inter ((measurable_pi_iff.2 fun i ↦ hm (n + i)) measurable_escape)
  have hI : MeasurableSet I := by
    apply MeasurableSet.of_compl
    rw [show Iᶜ = ⋃ n, lastAt X n from (last_union X).symm]
    exact MeasurableSet.iUnion hL
  have hmass : P Iᶜ = G * (1 - ρ) := by
    rw [show Iᶜ = ⋃ n, lastAt X n from (last_union X).symm, measure_iUnion (last_disjoint X) hL]
    calc ∑' n, P (lastAt X n) = ∑' n, P {ω | S n ω = 0} * (1 - ρ) :=
            tsum_congr fun n ↦ last_exit_probability X hm hi hid n
         _ = _ := ENNReal.tsum_mul_right
  have hbc (h : G ≠ ⊤) : P I = 0 := measure_setOfPred_frequently_eq_zero h
  have heq (h : ρ = 1) : P I = 1 := by
    have hz : P Iᶜ = 0 := by simp [hmass, h]
    have := measure_compl hI.compl (measure_ne_top P Iᶜ)
    simpa [hz] using this
  have hfin (h : ρ < 1) : G ≠ ⊤ := by
    intro hg
    have hz : 1 - ρ ≠ 0 := (tsub_pos_of_lt h).ne'
    have hinf : P Iᶜ = ⊤ := by rw [hmass, hg, ENNReal.top_mul hz]
    exact measure_ne_top P _ hinf
  have hiff : P I = 1 ↔ ρ = 1 := by
    refine ⟨fun h ↦ ?_, heq⟩
    by_contra hn
    exact zero_ne_one ((hbc (hfin (lt_of_le_of_ne hρ hn))).symm.trans h)
  have hgreen : P I = 1 ↔ G = ⊤ := by
    constructor
    · intro h; by_contra hn; exact zero_ne_one ((hbc hn).symm.trans h)
    · intro h; apply heq; by_contra hn; exact hfin (lt_of_le_of_ne hρ hn) h
  refine ⟨hiff.symm, hgreen, fun h ↦ hbc (hfin h), ?_, ?_⟩
  · by_cases h : ρ = 1
    · simp [h, hgreen.1 (heq h)]
    · have hlt := lt_of_le_of_ne hρ h
      have hw : P Iᶜ = 1 := by rw [measure_compl hI (measure_ne_top _ _), hbc (hfin hlt)]; simp
      have hz : 1 - ρ ≠ 0 := (tsub_pos_of_lt hlt).ne'
      have ht : 1 - ρ ≠ (⊤ : ℝ≥0∞) := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
      rw [← one_div, ENNReal.eq_div_iff hz ht, mul_comm, ← hmass, hw]
  · rw [lintegral_tsum (f := fun n ↦ ({ω | S n ω = 0} : Set Ω).indicator 1)
      (fun n ↦ (measurable_const.indicator (hA n)).aemeasurable)]
    exact tsum_congr fun n ↦ lintegral_indicator_one (hA n)

end ProbabilityTheory.LatticeWalk
