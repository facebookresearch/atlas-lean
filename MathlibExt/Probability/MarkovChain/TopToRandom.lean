/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Data.Fintype.Perm

/-!
# The top-to-random shuffle

Positions are numbered from the top. Count finite insertion histories backwards: the last
move is specified by the label of the card that was moved. Moving this label to the front
preserves agreement of two decks down to the distinguished card.
-/

namespace ProbabilityTheory.TopToRandom

open MeasureTheory Finset Filter Equiv
open scoped ENNReal

variable {n : ℕ}

private abbrev Card (n : ℕ) := Fin (n + 1)
private abbrev Deck (n : ℕ) := Perm (Card n)

private def run (d : Deck n) : (t : ℕ) → (Fin t → Card n) → Deck n
  | 0, _ => d
  | t + 1, w => (w (Fin.last t)).cycleRange.trans (run d t (Fin.init w))

/-- **Deck after top-to-random insertions.** Starting from an ordering $d$ of $n+1$ cards,
let $j_i$ specify the new position of the top card at move $i+1$, counting from zero at the
top. The deck at time $t$ records the card in each position after the first $t$ moves.

Source: Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§6.1, p. 75](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=91). -/
@[expose] public def deck (d : Perm (Fin (n + 1))) : ℕ → (ℕ → Fin (n + 1)) → Perm (Fin (n + 1))
  | 0, _ => d
  | t + 1, j => (j t).cycleRange.trans (deck d t j)

private lemma run_prefix (d : Deck n) (t : ℕ) (j : ℕ → Card n) :
    run d t (fun i ↦ j i) = deck d t j := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (Equiv.trans (j t).cycleRange) ih

/-- **Insertion choices for the top-to-random shuffle.** Each move on $n+1$ cards has an
independent insertion position, uniform among the $n+1$ available positions.

Source: Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§6.1, p. 75](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=91). -/
public noncomputable abbrev shuffleLaw (n : ℕ) : Measure (ℕ → Fin (n + 1)) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformOn Set.univ)

/-- **Reinsertion time of the original bottom card.** For a top-to-random shuffle starting
from $d$, this is the move immediately following the first time the card originally at the
bottom is on top. Its value is infinite if the card never reaches the top.

Source: Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§6.1, Proposition 6.1, pp. 75–76](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=92). -/
@[expose] public noncomputable def reinsertionTime (d : Perm (Fin (n + 1)))
    (j : ℕ → Fin (n + 1)) : WithTop ℕ :=
  hittingAfter (fun t w ↦ deck d t w 0) {d (Fin.last n)} 0 j + 1

private def undo (e : Deck n) (c : Card n) : Deck n :=
  (e.symm c).cycleRange.symm.trans e

private lemma undo_top (e : Deck n) (c : Card n) : undo e c 0 = c := by simp [undo]

private def pos (e : Deck n) (x : Card n) : ℕ := e.symm x

private lemma pos_undo (e : Deck n) (c x : Card n) :
    pos (undo e c) x = if x = c then 0 else if pos e x < pos e c then pos e x + 1 else pos e x := by
  change ((e.symm c).cycleRange (e.symm x) : ℕ) = _
  by_cases h : x = c
  · simp [h]
  rw [ite_eq_right h]
  by_cases hl : pos e x < pos e c
  · rw [ite_eq_left hl, Fin.coe_cycleRange_of_lt (show e.symm x < e.symm c from hl)]; rfl
  · rw [ite_eq_right hl, Fin.cycleRange_of_gt (lt_of_le_of_ne (not_lt.mp
      (show ¬ e.symm x < e.symm c from hl)) (fun h' ↦ h (e.symm.injective h'.symm)))]; rfl

-- The truncated rank identifies the ordered prefix through the original bottom card.
private def SamePrefix (B : Card n) (d e : Deck n) : Prop :=
  ∀ x, min (pos d x) (pos d B + 1) = min (pos e x) (pos e B + 1)

private lemma samePrefix_undo {B : Card n} {d e : Deck n} (h : SamePrefix B d e) (c : Card n) :
    SamePrefix B (undo d c) (undo e c) := by
  intro x
  have hB := h B
  have hc := h c
  have hx := h x
  have hpos (s : Deck n) (v : Card n) : pos s v = pos s c ↔ v = c := by
    exact ⟨fun h ↦ s.symm.injective (Fin.ext h), congrArg (pos s)⟩
  simp only [pos_undo]
  by_cases eq : x = c
  · simp [eq]
  have hd := (hpos d x).not.mpr eq
  have he := (hpos e x).not.mpr eq
  simp only [ite_eq_right eq]
  split_ifs <;> omega

private lemma samePrefix_start (d : Deck n) {e : Deck n} (h : SamePrefix (d (Fin.last n)) d e) :
    d = e := by
  have hb := h (d (Fin.last n))
  have hr : pos d (d (Fin.last n)) = n := by simp [pos]
  suffices hs : d.symm = e.symm from congrArg Equiv.symm hs
  ext x
  change pos d x = pos e x
  have hx := h x
  have h₁ := (d.symm x).isLt
  have h₂ := (e.symm x).isLt
  change pos d x < _ at h₁
  change pos e x < _ at h₂
  omega

private lemma samePrefix_top (B : Card n) (d e : Deck n) : SamePrefix B (undo d B) (undo e B) := by
  intro x
  have hne (s : Deck n) (hx : x ≠ B) : pos s x ≠ pos s B := by
    intro h; exact hx (s.symm.injective (Fin.ext h))
  by_cases hx : x = B
  · simp [pos_undo, hx]
  · have := hne d hx; have := hne e hx
    simp only [pos_undo, hx, ite_false, ite_true]
    split_ifs <;> omega

-- The mask specifies which top cards are allowed to be moved at each time. The all-true mask
-- gives ordinary shuffle histories; excluding the bottom card gives histories before its hit.
private def allowed (d : Deck n) (p : ℕ → Card n → Prop) : (t : ℕ) → (Fin t → Card n) → Prop
  | 0, _ => True
  | t + 1, w => allowed d p t (Fin.init w) ∧ p t (run d t (Fin.init w) 0)

private noncomputable def count (d : Deck n) (p : ℕ → Card n → Prop) (t : ℕ) (e : Deck n) : ℕ := by
  classical
  exact #{w : Fin t → Card n | allowed d p t w ∧ run d t w = e}

open Classical in
private lemma count_succ (d : Deck n) (p : ℕ → Card n → Prop) (t : ℕ) (e : Deck n) :
    count d p (t + 1) e = ∑ c, if p t c then count d p t (undo e c) else 0 := by
  classical
  rw [count, card_filter, ← (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ Card n)).sum_comp,
    Fintype.sum_prod_type]
  conv_rhs => rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro j _
  have h (s : Deck n) : (j.cycleRange.trans s = e) ↔ s = undo e (e j) := by
    simp only [undo, e.symm_apply_apply]
    constructor
    · rintro rfl; ext x; simp
    · rintro rfl; ext x; simp
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.init_snoc, Fin.snoc_last, run, allowed, h]
  split_ifs with hp
  · rw [count, card_filter]; apply sum_congr rfl; intro w _
    by_cases hs : run d t w = undo e (e j)
    · simp [hs, undo_top, hp]
    · simp [hs]
  · apply sum_eq_zero; intro w _
    by_cases hs : run d t w = undo e (e j)
    · simp [hs, undo_top, hp]
    · simp [hs]

private lemma count_prefix (d : Deck n) (p : ℕ → Card n → Prop) (t : ℕ) {e f : Deck n}
    (h : SamePrefix (d (Fin.last n)) e f) : count d p t e = count d p t f := by
  classical
  induction t generalizing e f with
  | zero =>
    have he : d = e ↔ d = f := by
      constructor
      · rintro rfl; exact samePrefix_start d h
      · rintro rfl; exact samePrefix_start d (fun x ↦ (h x).symm)
    simp only [count, allowed, run, true_and, he]
  | succ t ih =>
    rw [count_succ, count_succ]
    exact sum_congr rfl fun c _ ↦ by split_ifs <;> simp [ih (samePrefix_undo h c)]

private lemma allowed_prefix (d : Deck n) (p : ℕ → Card n → Prop) (t : ℕ) (j : ℕ → Card n) :
    allowed d p t (fun i ↦ j i) ↔ ∀ k < t, p k (deck d k j 0) := by
  induction t with
  | zero => simp [allowed]
  | succ t ih =>
    change (allowed d p t (fun i ↦ j i) ∧ p t (run d t (fun i ↦ j i) 0)) ↔ _
    rw [ih, run_prefix]
    exact ⟨fun ⟨h, ht⟩ k hk ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (h k)
      (fun he ↦ he ▸ ht), fun h ↦ ⟨fun k hk ↦ h k (by omega), h t (by omega)⟩⟩

private lemma slot_indep : iIndepFun (fun i (w : ℕ → Card n) ↦ w i) (shuffleLaw n) :=
  iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)

private lemma prefix_law (t : ℕ) : HasLaw (fun (w : ℕ → Card n) (i : Fin t) ↦ w i)
    (uniformOn Set.univ) (shuffleLaw n) := by
  have h := (slot_indep.precomp (Fin.val_injective (n := t))).hasLaw_pi
    (fun i : Fin t ↦ (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ uniformOn (Set.univ : Set (Card n))) i.val).hasLaw)
  simpa only [← uniformOn_pi, Set.pi_univ, shuffleLaw, Function.eval] using h

private lemma measure_histories (d : Deck n) (p : ℕ → Card n → Prop) (t : ℕ) (e : Deck n) :
    shuffleLaw n {j | (∀ k < t, p k (deck d k j 0)) ∧ deck d t j = e} =
      count d p t e / ((n + 1 : ℕ) : ℝ≥0∞) ^ t := by
  classical
  let S := {w : Fin t → Card n | allowed d p t w ∧ run d t w = e}
  have h := (prefix_law (n := n) t).measure_eq (p := fun w ↦ w ∈ S) .of_discrete
  have hs : S = ↑(univ.filter fun w : Fin t → Card n ↦ allowed d p t w ∧ run d t w = e) := by
    ext; simp [S]
  change shuffleLaw n {j | (fun i : Fin t ↦ j i.val) ∈ S} = uniformOn Set.univ S at h
  simpa only [S, Set.mem_ofPred_eq, allowed_prefix, run_prefix] using h.trans (by
    rw [uniformOn_univ, hs, Measure.count_apply_finset, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_pow]; rfl)

private lemma deck_meas (d : Deck n) (t : ℕ) (P : Deck n → Prop) :
    MeasurableSet {j | P (deck d t j)} := by
  simp_rw [← run_prefix]
  have hm : Measurable (fun (w : ℕ → Card n) (i : Fin t) ↦ w i.val) :=
    Measurable.of_eval (fun i ↦ measurable_pi_apply (i : ℕ))
  exact hm (t := {w | P (run d t w)}) .of_discrete

private noncomputable abbrev firstTop (d : Deck n) :=
  hittingAfter (fun t w ↦ deck d t w 0) {d (Fin.last n)} 0

private lemma time_eq_succ (d : Deck n) (t : ℕ) (j : ℕ → Card n) :
    reinsertionTime d j = ↑(t + 1) ↔
      (∀ k < t, deck d k j 0 ≠ d (Fin.last n)) ∧ deck d t j 0 = d (Fin.last n) := by
  have ht : firstTop d j = (t : WithTop ℕ) ↔
      firstTop d j ≤ (t : WithTop ℕ) ∧ ¬ firstTop d j < (t : WithTop ℕ) :=
    ⟨fun h ↦ ⟨h.le, not_lt_of_ge h.ge⟩, fun h ↦ h.1.antisymm (not_lt.mp h.2)⟩
  have hs : reinsertionTime d j = ↑(t + 1) ↔ firstTop d j = ↑t := by
    change firstTop d j + (1 : WithTop ℕ) = ↑(t + 1) ↔ _
    cases firstTop d j with
    | top => exact iff_of_false (by exact WithTop.top_ne_coe) WithTop.top_ne_coe
    | coe a =>
      change (WithTop.some (a + 1) = WithTop.some (t + 1) ↔ WithTop.some a = WithTop.some t)
      simp only [WithTop.coe_eq_coe, Nat.add_right_cancel_iff]
  rw [hs, ht]
  have hle : firstTop d j ≤ ↑t ↔ _ := hittingAfter_le_iff (n := 0) (i := t) (ω := j)
    (u := fun t w ↦ deck d t w 0) (s := {d (Fin.last n)})
  have hlt : firstTop d j < ↑t ↔ _ := hittingAfter_lt_iff (n := 0) (i := t) (ω := j)
    (u := fun t w ↦ deck d t w 0) (s := {d (Fin.last n)})
  rw [hle, hlt]
  simp only [Set.mem_Icc, Nat.zero_le, true_and, Set.mem_Ico, Set.mem_singleton_iff,
    not_exists, not_and]
  constructor
  · rintro ⟨⟨k, hkt, hk⟩, h⟩
    exact ⟨h, (show k = t from le_antisymm hkt (not_lt.mp fun hl ↦ h k hl hk)) ▸ hk⟩
  · rintro ⟨h, htop⟩
    exact ⟨⟨t, le_rfl, htop⟩, h⟩

private lemma time_ne_zero (d : Deck n) (j : ℕ → Card n) : reinsertionTime d j ≠ 0 := by
  change firstTop d j + (1 : WithTop ℕ) ≠ 0
  cases firstTop d j with
  | top => simp
  | coe a => exact fun h ↦ Nat.succ_ne_zero a (WithTop.coe_inj.mp h)

private lemma hits_of_frequently_last (d : Deck n) (j : ℕ → Card n)
    (hj : ∃ᶠ k in atTop, j k = Fin.last n) : ∃ t, deck d t j 0 = d (Fin.last n) := by
  classical
  by_contra! h
  let B := d (Fin.last n)
  let r (t : ℕ) := pos (deck d t j) B
  have hstep (t : ℕ) : r (t + 1) ≤ r t ∧ (j t = Fin.last n → r (t + 1) < r t) := by
    have hne : (deck d t j).symm B ≠ 0 := by
      intro he; apply h t; rw [← he]; exact Equiv.apply_symm_apply _ _
    change ((j t).cycleRange.symm ((deck d t j).symm B) : ℕ) ≤ _ ∧ _
    change _ ≤ ((deck d t j).symm B : ℕ) ∧ (j t = Fin.last n →
      ((j t).cycleRange.symm ((deck d t j).symm B) : ℕ) < ((deck d t j).symm B : ℕ))
    generalize (deck d t j).symm B = z at hne ⊢
    cases z using Fin.cases with
    | zero => exact False.elim (hne rfl)
    | succ i =>
      rw [Fin.cycleRange_symm_succ]
      constructor
      · by_cases hlt : i.castSucc < j t
        · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; exact Nat.le_succ _
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]
      · intro hl; rw [hl, Fin.succAbove_last_apply]; exact Nat.lt_succ_self _
  have hm := antitone_nat_of_succ_le (fun t ↦ (hstep t).1)
  have hex : ∃ m, ∃ k, r k = m := ⟨_, 0, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  obtain ⟨t, hst, ht⟩ := frequently_atTop.1 hj s
  have low : Nat.find hex ≤ r (t + 1) := Nat.find_min' hex ⟨_, rfl⟩
  exact (not_lt_of_ge low) (((hstep t).2 ht).trans_le ((hm hst).trans_eq hs))

private lemma ae_time_finite (d : Deck n) : ∀ᵐ j ∂shuffleLaw n, reinsertionTime d j ≠ ⊤ := by
  let E (t : ℕ) := {j : ℕ → Card n | j t = Fin.last n}
  have hm (t) : MeasurableSet (E t) := (measurable_pi_apply t) (measurableSet_singleton _)
  have hi : iIndepSet E (shuffleLaw n) := (iIndepSet_iff_meas_biInter hm).2 fun s ↦
    slot_indep.meas_biInter (fun i _ ↦ ⟨{Fin.last n}, measurableSet_singleton _, rfl⟩)
  have hE (t) : shuffleLaw n (E t) = (↑(n + 1) : ℝ≥0∞)⁻¹ := by
    rw [show shuffleLaw n (E t) = uniformOn Set.univ {Fin.last n} from
      (measurePreserving_eval_infinitePi _ t).measure_preimage
        (measurableSet_singleton _).nullMeasurableSet]
    simp [uniformOn_univ]
  have hlim := measure_limsup_eq_one hm hi (by
    simp_rw [hE]; apply ENNReal.tsum_const_eq_top_of_ne_zero; simp)
  have hae : ∀ᵐ j ∂shuffleLaw n, j ∈ limsup E atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).2 hlim
  filter_upwards [hae] with j hj
  obtain ⟨t, ht⟩ := hits_of_frequently_last d j (mem_limsup_iff_frequently_mem.mp hj)
  have hfin : firstTop d j ≠ ⊤ := by
    intro he
    exact (hittingAfter_eq_top_iff (n := 0) (ω := j) (u := fun t w ↦ deck d t w 0)
      (s := {d (Fin.last n)})).mp he t (Nat.zero_le _) ht
  change firstTop d j + (1 : WithTop ℕ) ≠ ⊤
  simpa using hfin

/-- **The reinsertion is a stopping time.** For the top-to-random shuffle the first
reinsertion of the original bottom card is a stopping time for any filtration to which the
sequence of top cards is adapted.

Source: Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§6.2, Example 6.5, p. 77](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=93);
the example uses the natural filtration. -/
public theorem isStoppingTime_reinsertionTime (d : Perm (Fin (n + 1)))
    {F : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Fin (n + 1)))}
    (h : Adapted F (fun t j ↦ deck d t j 0)) : IsStoppingTime F (reinsertionTime d) :=
  (h.isStoppingTime_hittingAfter (n := 0) (measurableSet_singleton (d (Fin.last n)))).add_const' 1

private lemma clock_meas (d : Deck n) : Measurable (reinsertionTime d) := by
  have h := isStoppingTime_reinsertionTime d (F := Filtration.const ℕ _ le_rfl)
    (fun t s _ ↦ deck_meas d t (fun e ↦ e 0 ∈ s))
  exact h.measurable.mono h.measurableSpace_le le_rfl

private lemma stopped_mass_eq (d : Deck n) (t : ℕ) (e f : Deck n) :
    shuffleLaw n {j | reinsertionTime d j = ↑t ∧ deck d t j = e} =
    shuffleLaw n {j | reinsertionTime d j = ↑t ∧ deck d t j = f} := by
  classical
  cases t with
  | zero => simp [time_ne_zero]
  | succ t =>
    let B := d (Fin.last n)
    let p (i : ℕ) (c : Card n) := if i = t then c = B else c ≠ B
    have hp (j) : reinsertionTime d j = ↑(t + 1) ↔ ∀ k < t + 1, p k (deck d k j 0) := by
      rw [time_eq_succ]
      constructor
      · rintro ⟨h, h'⟩ k hk
        by_cases he : k = t
        · subst k; simpa [p] using h'
        · simpa [p, he] using h k (by omega)
      · intro h
        exact ⟨fun k hk ↦ by simpa [p, hk.ne] using h k (by omega),
          by simpa [p] using h t (by omega)⟩
    have hc (s : Deck n) : count d p (t + 1) s = count d p t (undo s B) := by
      rw [count_succ]; simp [p]
    simp_rw [hp]
    rw [measure_histories, measure_histories, hc, hc, count_prefix d p t (samePrefix_top B e f)]

-- Sum the probabilities of disjoint fibers without putting an auxiliary measurable space on decks.
private lemma by_fibers {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Countable α]
    (A : Set Ω) (g : Ω → α) (hm : ∀ x, MeasurableSet {ω | ω ∈ A ∧ g ω = x}) :
    μ A = ∑' x, μ {ω | ω ∈ A ∧ g ω = x} := by
  rw [← measure_iUnion _ hm]
  · congr 1; ext; simp
  · intro x y hxy
    exact Set.disjoint_left.2 fun _ hx hy ↦ hxy (hx.2.symm.trans hy.2)

private lemma deck_event_sum (d : Deck n) (t : ℕ) (P : Deck n → Prop) [DecidablePred P] :
    shuffleLaw n {j | P (deck d t j)} =
      ∑ e, if P e then shuffleLaw n {j | deck d t j = e} else 0 := by
  rw [by_fibers _ _ (deck d t) (fun e ↦ deck_meas d t (fun s ↦ P s ∧ s = e)), tsum_fintype]
  apply sum_congr rfl
  intro e _
  have heq : {ω | ω ∈ {j | P (deck d t j)} ∧ deck d t ω = e} =
      if P e then {j | deck d t j = e} else ∅ := by
    ext j; by_cases hj : deck d t j = e <;> by_cases hp : P e <;> simp [hp, hj]
  rw [heq]; split_ifs <;> simp

private lemma mass_prefix (d : Deck n) (t : ℕ) {e f : Deck n}
    (h : SamePrefix (d (Fin.last n)) e f) :
    shuffleLaw n {j | deck d t j = e} = shuffleLaw n {j | deck d t j = f} := by
  have hm (s : Deck n) := measure_histories d (fun _ _ ↦ True) t s
  simp only [implies_true, true_and] at hm
  rw [hm, hm, count_prefix d _ t h]

private lemma symm_fix {k : Card n} (σ : Deck n) (hσ : ∀ i ≤ k, σ i = i) {i : Card n}
    (hi : i ≤ k) : σ.symm i = i := σ.injective (by simp [hσ i hi])

private lemma permutes_suffix {k : Card n} (σ : Deck n) (hσ : ∀ i ≤ k, σ i = i) :
    σ '' Set.Ioi k = Set.Ioi k := by
  ext x
  rw [Equiv.image_eq_preimage_symm]
  change k < σ.symm x ↔ k < x
  constructor
  · contrapose!; exact fun h ↦ (symm_fix σ hσ h).le.trans h
  · contrapose!; intro h
    exact (σ.apply_symm_apply x).symm.le.trans ((hσ _ h).le.trans h)

private lemma reorder_prefix {k : Card n} (σ e : Deck n) (hσ : ∀ i ≤ k, σ i = i) :
    SamePrefix (e k) e (σ.trans e) := by
  intro x
  have hk := symm_fix σ hσ (le_refl k)
  have hi : k < σ.symm (e.symm x) ↔ k < e.symm x := by
    change e.symm x ∈ σ.symm ⁻¹' Set.Ioi k ↔ e.symm x ∈ Set.Ioi k
    rw [← Equiv.image_eq_preimage_symm, permutes_suffix σ hσ]
  simp only [pos, Equiv.symm_apply_apply, Equiv.symm_trans_apply, hk]
  by_cases h : e.symm x ≤ k
  · rw [symm_fix σ hσ h]
  · have h₁ : k.val < (e.symm x).val := lt_of_not_ge h
    have h₂ : k.val < (σ.symm (e.symm x)).val := hi.mpr h₁
    omega

/-- **Uniform order below the original bottom card.** In a top-to-random shuffle, fix a time,
position $k$ and set of labels $S$. On the event that the original bottom card is in position
$k$ and the cards beneath it have label set $S$, permuting the positions beneath $k$ leaves
the deck law unchanged: every ordering of the cards in $S$ is equally likely. The equality
of joint probabilities also applies when the conditioning event has probability zero.

Source: Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§6.1, Proposition 6.1, p. 76](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=92). The proposition gives uniformity of the
lower-card order; invariance for events that also specify the order above the original bottom
card is proved here. -/
public theorem uniform_below_bottom (d : Perm (Fin (n + 1))) (t : ℕ) (k : Fin (n + 1))
    (S : Set (Fin (n + 1))) (σ : Perm (Fin (n + 1))) (hσ : ∀ i ≤ k, σ i = i)
    (A : Set (Perm (Fin (n + 1)))) :
    shuffleLaw n {j | deck d t j k = d (Fin.last n) ∧ deck d t j '' Set.Ioi k = S ∧
      deck d t j ∈ A} =
    shuffleLaw n {j | deck d t j k = d (Fin.last n) ∧ deck d t j '' Set.Ioi k = S ∧
      σ.trans (deck d t j) ∈ A} := by
  classical
  let valid (e : Deck n) := e k = d (Fin.last n) ∧ e '' Set.Ioi k = S
  have hv (e : Deck n) : valid (σ.trans e) ↔ valid e := by
    simp only [valid, Equiv.trans_apply, hσ k le_rfl, Equiv.coe_trans, Set.image_comp,
      permutes_suffix σ hσ]
  simp_rw [← and_assoc]
  rw [deck_event_sum d t (fun e ↦ valid e ∧ e ∈ A),
    deck_event_sum d t (fun e ↦ valid e ∧ σ.trans e ∈ A)]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight σ)]
  apply sum_congr rfl
  intro e _
  change (if valid (σ.trans e) ∧ σ.trans e ∈ A then _ else _) = _
  simp only [hv]
  split_ifs with h
  · exact (mass_prefix d t (h.1.1 ▸ reorder_prefix σ e hσ)).symm
  · rfl

private lemma joint_finite (d : Deck n) (t : ℕ) (e : Deck n) :
    shuffleLaw n {j | reinsertionTime d j = ↑t ∧ deck d t j = e} =
      shuffleLaw n {j | reinsertionTime d j = ↑t} / (n + 1).factorial := by
  have ht : MeasurableSet {j | reinsertionTime d j = ↑t} :=
    (clock_meas d) (measurableSet_singleton _)
  have h := by_fibers (shuffleLaw n) _ (deck d t)
    (fun s ↦ ht.inter (deck_meas d t (· = s)))
  simp only [Set.mem_ofPred_eq, tsum_fintype] at h
  simp_rw [stopped_mass_eq d t _ e] at h
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin] at h
  exact (ENNReal.eq_div_iff (by positivity) (by finiteness)).mpr h.symm

private noncomputable abbrev clock (d : Deck n) (j : ℕ → Card n) := (reinsertionTime d j).untopD 0

private lemma clock_event (d : Deck n) (t : ℕ) :
    {j | clock d j = t} =ᵐ[shuffleLaw n] {j | reinsertionTime d j = ↑t} := by
  filter_upwards [ae_time_finite d] with j hj
  change (reinsertionTime d j).untopD 0 = t ↔ reinsertionTime d j = ↑t
  generalize heq : reinsertionTime d j = z at hj ⊢
  cases z with
  | top => contradiction
  | coe k => exact WithTop.coe_eq_coe.symm

private lemma joint_clock (d : Deck n) (t : ℕ) (e : Deck n) :
    shuffleLaw n {j | clock d j = t ∧ deck d (clock d j) j = e} =
      shuffleLaw n {j | clock d j = t} / (n + 1).factorial := by
  rw [(clock_event d t).measure_eq, ← joint_finite d t e]
  apply measure_congr
  filter_upwards [clock_event d t] with j hj
  change clock d j = t ↔ reinsertionTime d j = ↑t at hj
  by_cases h : clock d j = t <;> simp_all

/-- **Strong stationarity of top-to-random reinsertion.** Let $\tau$ be one move after the
original bottom card first reaches the top in a shuffle of $n+1$ cards. This time is finite
almost surely. For every deck order $e$, the probability of observing $e$ at $\tau$ is
$1/(n+1)!$, and for every $t$ the probability of observing $e$ and $\tau=t$ is
$\mathbb P(\tau=t)/(n+1)!$.

Source: Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§6.1, Proposition 6.1, pp. 75–76](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=92), for uniformity and independence.
Almost-sure finiteness also follows from [§6.5.3, p. 82](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=98) and
[§2.2, Proposition 2.3, pp. 22–23](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=38). -/
public theorem uniform_at_reinsertion (d : Perm (Fin (n + 1))) :
    (∀ᵐ j ∂shuffleLaw n, reinsertionTime d j ≠ ⊤) ∧ ∀ e : Perm (Fin (n + 1)),
      shuffleLaw n {j | deck d ((reinsertionTime d j).untopD 0) j = e} =
        1 / (n + 1).factorial ∧ ∀ t : ℕ,
      shuffleLaw n {j | reinsertionTime d j = ↑t ∧ deck d t j = e} =
        shuffleLaw n {j | reinsertionTime d j = ↑t} / (n + 1).factorial := by
  refine ⟨ae_time_finite d, fun e ↦ ⟨?_, fun t ↦ joint_finite d t e⟩⟩
  have hc : Measurable (clock d) := (measurable_of_countable _).comp (clock_meas d)
  have h t : MeasurableSet {j | deck d (clock d j) j = e ∧ clock d j = t} := by
    have eq : {j | deck d (clock d j) j = e ∧ clock d j = t} =
        {j | clock d j = t} ∩ {j | deck d t j = e} := by ext; simp [and_comm]; grind
    rw [eq]; exact (hc (measurableSet_singleton _)).inter (deck_meas d t (· = e))
  have part := by_fibers (shuffleLaw n) Set.univ (clock d)
    (fun t ↦ by simpa only [Set.mem_univ, true_and] using
      (show MeasurableSet {j | clock d j = t} from hc (measurableSet_singleton _)))
  simp only [Set.mem_univ, true_and, measure_univ] at part
  change shuffleLaw n {j | deck d (clock d j) j = e} = _
  rw [by_fibers _ _ (clock d) h]
  simp only [Set.mem_ofPred_eq]
  have hj (t : ℕ) : shuffleLaw n {j | deck d (clock d j) j = e ∧ clock d j = t} =
      shuffleLaw n {j | clock d j = t} / (n + 1).factorial := by
    simpa only [and_comm] using joint_clock d t e
  simp_rw [hj, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ← part]

end ProbabilityTheory.TopToRandom
