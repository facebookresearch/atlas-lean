/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaite
public import MathlibExt.GameTheory.SocialChoice.MetricDistortion
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounds on the metric distortion of voting rules

For the metric elections and distortions of
`MathlibExt.GameTheory.SocialChoice.MetricDistortion`, this file proves three bounds. With two
candidates and an even, positive number of voters, every deterministic voting rule has
distortion at least `3`, in the `ε` form of the source as well. With `n ≥ 1` voters and at least
two candidates, random dictatorship, the first choice of a uniformly random voter, has randomized
distortion exactly `3 - 2 / n`. With two candidates and an even number of voters, every randomized
voting rule has randomized distortion at least `2`.

## Main results

* `three_le_distortion`: no deterministic voting rule has metric distortion below three.
* `randomizedDistortion_randomDictatorship`: random dictatorship has metric distortion `3 - 2 / n`,
  and every randomized rule has distortion at least `2` with two candidates and an even number of
  voters.

## Implementation notes

The distortions are those of a fixed type `V` of voters and a fixed type `C` of candidates, so
each bound states the sizes it holds for. The two lower bounds take an even number of voters, as
the sources' proofs do: with a single voter, the rule that outputs her first choice has
distortion `1`. With a single candidate every rule has distortion `1`.

`IsConsistent` constrains only strict inequalities between distances, so a voter halfway between
two candidates may rank either one first. The lower bounds are therefore attained, by pseudometrics
on the real line (`lineMetric`), rather than approached as in the sources, which perturb such
voters by an `ε > 0`. The upper bound `3 - 2 / n` comes from the triangle inequality
`d(u, top v) ≤ d(u, o) + d(o, v) + d(v, top v)` for the first choice `top v` of a voter `v` and a
candidate `o` of least social cost, with `d(v, top v) ≤ d(v, o)` by consistency.

`firstChoice` is the candidate that a strict total order on a finite nonempty type ranks first,
its top-ranked candidate in the sense of `GibbardSatterthwaiteWanted.IsTopRanked`, and
`randomDictatorship` is the image of the uniform distribution on the voters (`uniformVoter`) under
the voters' first choices. Mathlib's `PMF.uniformOfFintype` is deprecated in favor of a measure,
so `uniformVoter` is built with `PMF.ofFintype`.

## References

* E. Anshelevich, O. Bhardwaj, E. Elkind, J. Postl and P. Skowron, *Approximating optimal social
  choice under metric preferences*, Artificial Intelligence 264 (2018) 27–51 (the accepted
  manuscript, read on the Oxford University Research Archive), Section 3, Theorem 4.
* E. Anshelevich and J. Postl, *Randomized social choice functions under metric preferences*,
  Journal of Artificial Intelligence Research 58 (2017) 797–827 (the published article), Section 3,
  Theorems 1 and 5.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace MathlibExt.GameTheory.SocialChoice.MetricDistortionBounds

open MathlibExt.GameTheory.SocialChoice.MetricDistortion
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaiteWanted (IsTopRanked)

variable {V C : Type*}

/-! ### First choices and random dictatorship -/

-- A strict total order on a finite nonempty type has a top-ranked element.
theorem exists_isTopRanked [Finite C] [Nonempty C] (o : MathlibExt.Order.StrictTotalOrder C) :
    ∃ a, IsTopRanked o a := by
  have : IsTrans C o.lt := ⟨fun _ _ _ h₁ h₂ => o.trans h₁ h₂⟩
  have : Std.Irrefl o.lt := ⟨o.irrefl⟩
  obtain ⟨a, -, ha⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl o.lt).has_min Set.univ Set.univ_nonempty
  refine ⟨a, fun b hb => ?_⟩
  rcases o.total hb with h | h
  · exact absurd h (ha b (Set.mem_univ b))
  · exact h

-- The candidate that a ranking puts first, its top-ranked candidate.
@[nolint docBlame]
noncomputable def firstChoice [Finite C] [Nonempty C] (o : MathlibExt.Order.StrictTotalOrder C) :
    C :=
  (exists_isTopRanked o).choose

-- A ranking's first choice is top-ranked.
theorem isTopRanked_firstChoice [Finite C] [Nonempty C] (o : MathlibExt.Order.StrictTotalOrder C) :
    IsTopRanked o (firstChoice o) :=
  (exists_isTopRanked o).choose_spec

-- A top-ranked candidate is the first choice.
theorem firstChoice_eq [Finite C] [Nonempty C] {o : MathlibExt.Order.StrictTotalOrder C} {a : C}
    (h : IsTopRanked o a) : firstChoice o = a := by
  by_contra hne
  exact o.irrefl a (o.trans (h _ hne) (isTopRanked_firstChoice o a (Ne.symm hne)))

-- Under a consistent pseudometric, a voter is at least as close to her first choice as to every
-- candidate.
theorem dist_firstChoice_le [Finite C] [Nonempty C] {σ : Profile C V}
    {d : PseudoMetric (V ⊕ C) ℝ} (h : IsConsistent σ d) (v : V) (c : C) :
    d (.inl v) (.inr (firstChoice (σ v))) ≤ d (.inl v) (.inr c) := by
  by_contra hle
  have hlt := not_le.mp hle
  have h1 := h v c (firstChoice (σ v)) hlt
  by_cases hc : c = firstChoice (σ v)
  · rw [hc] at hlt
    exact lt_irrefl _ hlt
  · exact (σ v).irrefl _ ((σ v).trans h1 (isTopRanked_firstChoice (σ v) c hc))

-- The uniform distribution on a finite nonempty type of voters.
@[nolint docBlame]
noncomputable def uniformVoter (V : Type*) [Fintype V] [Nonempty V] : PMF V :=
  PMF.ofFintype (fun _ => (Fintype.card V : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

-- Random dictatorship: the first choice of a uniformly random voter.
@[nolint docBlame]
noncomputable def randomDictatorship [Fintype V] [Nonempty V] [Finite C] [Nonempty C]
    (σ : Profile C V) : PMF C :=
  (uniformVoter V).map fun v => firstChoice (σ v)

-- The expected value of a function of random dictatorship's candidate.
theorem sum_randomDictatorship_mul [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile C V) (x : C → ℝ≥0∞) :
    ∑ c, randomDictatorship σ c * x c =
      ∑ v, (Fintype.card V : ℝ≥0∞)⁻¹ * x (firstChoice (σ v)) := by
  classical
  simp only [randomDictatorship, PMF.map_apply, uniformVoter, PMF.ofFintype_apply, tsum_fintype,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

/-! ### Pseudometrics of positions on the real line -/

-- The pseudometric of positions on the real line.
private noncomputable def lineMetric {X : Type*} (p : X → ℝ) : PseudoMetric X ℝ where
  toFun x y := |p x - p y|
  refl' _ := by simp
  symm' _ _ := abs_sub_comm _ _
  triangle' _ _ _ := abs_sub_le _ _ _

private theorem lineMetric_apply {X : Type*} (p : X → ℝ) (x y : X) :
    lineMetric p x y = |p x - p y| := rfl

-- A strict total order from an injective score: lower scores rank higher.
private def ofScore (s : C → ℕ) (hs : Function.Injective s) :
    MathlibExt.Order.StrictTotalOrder C where
  lt a b := s a < s b
  irrefl _ := lt_irrefl _
  trans := lt_trans
  total h := lt_or_gt_of_ne (hs.ne h)

/-! ### Averages in `[0, ∞]` -/

-- An average of nonnegative reals, taken in `[0, ∞]`.
private theorem sum_inv_mul_ofReal [Fintype V] [Nonempty V] (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) :
    ∑ v, (Fintype.card V : ℝ≥0∞)⁻¹ * ENNReal.ofReal (x v) =
      ENNReal.ofReal ((∑ v, x v) / Fintype.card V) := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun v _ => hx v,
    ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]

-- The least social cost in `[0, ∞]` is that of a minimizer.
private theorem iInf_ofReal_socialCost [Fintype V] {d : PseudoMetric (V ⊕ C) ℝ}
    {o : C} (ho : ∀ c, socialCost d o ≤ socialCost d c) :
    (⨅ c, ENNReal.ofReal (socialCost d c)) = ENNReal.ofReal (socialCost d o) :=
  le_antisymm (iInf_le _ o) (le_iInf fun c => ENNReal.ofReal_le_ofReal (ho c))

private theorem socialCost_nonneg [Fintype V] (d : PseudoMetric (V ⊕ C) ℝ) (c : C) :
    0 ≤ socialCost d c :=
  Finset.sum_nonneg fun _ _ => d.nonneg _ _

/-! ### The distortion of random dictatorship -/

-- The total social cost of the voters' first choices is at most `3 n - 2` times every social
-- cost, under a consistent pseudometric.
private theorem sum_socialCost_firstChoice_le [Fintype V] [Finite C] [Nonempty C]
    {σ : Profile C V} {d : PseudoMetric (V ⊕ C) ℝ} (h : IsConsistent σ d) (o : C) :
    ∑ v, socialCost d (firstChoice (σ v)) ≤
      (3 * Fintype.card V - 2) * socialCost d o := by
  classical
  -- for each voter `v`, the cost of her first choice for `u` is at most `d u o + 2 d v o`, and
  -- at most `d v o` for `u = v`
  have hpt : ∀ v u, d (.inl u) (.inr (firstChoice (σ v))) + (if u = v then 2 * d (.inl v) (.inr o)
      else 0) ≤ d (.inl u) (.inr o) + 2 * d (.inl v) (.inr o) := by
    intro v u
    have hv := dist_firstChoice_le h v o
    by_cases huv : u = v
    · subst huv
      simp only [ite_true]
      linarith
    · simp only [huv, ite_false, add_zero]
      have t1 := d.triangle (.inl u) (.inr o) (.inr (firstChoice (σ v)))
      have t2 := d.triangle (.inr o) (.inl v) (.inr (firstChoice (σ v)))
      have hs : d (.inr o) (.inl v) = d (.inl v) (.inr o) := d.symm _ _
      linarith
  have hv : ∀ v, socialCost d (firstChoice (σ v)) + 2 * d (.inl v) (.inr o) ≤
      socialCost d o + 2 * Fintype.card V * d (.inl v) (.inr o) := by
    intro v
    have := Finset.sum_le_sum fun u (_ : u ∈ univ) => hpt v u
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    simp only [socialCost]
    linarith
  have := Finset.sum_le_sum fun v (_ : v ∈ univ) => hv v
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at this
  have hsc : socialCost d o = ∑ v, d (.inl v) (.inr o) := rfl
  rw [← hsc] at this
  nlinarith [socialCost_nonneg d o]

-- Random dictatorship's distortion is at most `3 - 2 / n`.
private theorem randomizedDistortion_randomDictatorship_le [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C] :
    randomizedDistortion (randomDictatorship (V := V) (C := C)) ≤
      ENNReal.ofReal (3 - 2 / Fintype.card V) := by
  classical
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hr : 1 ≤ 3 - 2 / (Fintype.card V : ℝ) := by
    have : 2 / (Fintype.card V : ℝ) ≤ 2 := div_le_self (by norm_num) hn
    linarith
  refine iSup_le fun σ => iSup_le fun d => iSup_le fun h => ?_
  obtain ⟨o, -, ho⟩ := Finset.exists_min_image univ (socialCost d) univ_nonempty
  have ho' : ∀ c, socialCost d o ≤ socialCost d c := fun c => ho c (mem_univ c)
  rw [iInf_ofReal_socialCost ho', sum_randomDictatorship_mul,
    sum_inv_mul_ofReal _ fun v => socialCost_nonneg d _]
  have hsum := sum_socialCost_firstChoice_le h o
  have hn0 : (0 : ℝ) < Fintype.card V := by linarith
  have hE : (∑ v, socialCost d (firstChoice (σ v))) / Fintype.card V ≤
      (3 - 2 / Fintype.card V) * socialCost d o := by
    rw [div_le_iff₀ hn0]
    have : (3 - 2 / (Fintype.card V : ℝ)) * socialCost d o * Fintype.card V =
        (3 * Fintype.card V - 2) * socialCost d o := by
      field_simp
    linarith
  have hE0 : 0 ≤ (∑ v, socialCost d (firstChoice (σ v))) / Fintype.card V :=
    div_nonneg (Finset.sum_nonneg fun v _ => socialCost_nonneg d _) hn0.le
  rcases (socialCost_nonneg d o).lt_or_eq with hpos | hzero
  · have hne : ENNReal.ofReal (socialCost d o) ≠ 0 := by simpa using hpos
    have hc : costRatio (ENNReal.ofReal ((∑ v, socialCost d (firstChoice (σ v))) /
        Fintype.card V)) (ENNReal.ofReal (socialCost d o)) =
        ENNReal.ofReal ((∑ v, socialCost d (firstChoice (σ v))) / Fintype.card V) /
          ENNReal.ofReal (socialCost d o) := by
      simp [costRatio, hne]
    rw [hc, ENNReal.div_le_iff hne ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal hE
  · rw [← hzero] at hE
    have h0 : (∑ v, socialCost d (firstChoice (σ v))) / Fintype.card V = 0 :=
      le_antisymm (by simpa using hE) hE0
    have hc : costRatio 0 0 = 1 := by simp [costRatio]
    rw [h0, ← hzero, ENNReal.ofReal_zero, hc]
    exact ENNReal.one_le_ofReal.mpr hr

/-! ### Rankings and sums for the examples -/

-- The score of a candidate in the ranking that puts `a` first and `b` second.
private noncomputable def rankScore [Fintype C] [DecidableEq C] (a b c : C) : ℕ :=
  if c = a then 0 else if c = b then 1 else 2 + (Fintype.equivFin C c : ℕ)

-- The ranking that puts `a` first, `b` second and the other candidates after them.
private noncomputable def rankFirst [Fintype C] [DecidableEq C] (a b : C) :
    MathlibExt.Order.StrictTotalOrder C :=
  ofScore (rankScore a b) (by
    intro x y hxy
    simp only [rankScore] at hxy
    split_ifs at hxy with h1 h2 h3 h4 h3 h4 h3 h4 <;>
      first
      | (subst_vars; rfl)
      | omega
      | exact (Fintype.equivFin C).injective (Fin.ext (by omega)))

private theorem rankFirst_lt_iff [Fintype C] [DecidableEq C] (a b x y : C) :
    MathlibExt.GameTheory.SocialChoice.ArrowWanted.StrictTotalOrder.lt (rankFirst a b) x y ↔
      rankScore a b x < rankScore a b y :=
  Iff.rfl

private theorem firstChoice_rankFirst [Fintype C] [DecidableEq C] [Nonempty C] (a b : C) :
    firstChoice (rankFirst a b) = a :=
  firstChoice_eq fun c hc => by
    change rankScore a b a < rankScore a b c
    simp only [rankScore, hc, ite_true, ite_false]
    split_ifs <;> omega

-- A sum over the voters with one voter singled out.
private theorem sum_ite_eq_add [Fintype V] [DecidableEq V] (w : V) (x y : ℝ) :
    ∑ v, (if v = w then x else y) = x + (Fintype.card V - 1) * y := by
  rw [← Finset.add_sum_erase _ _ (mem_univ w), show (if w = w then x else y) = x by simp]
  have : ∀ v ∈ univ.erase w, (if v = w then x else y) = y := fun v hv => by
    simp [ne_of_mem_erase hv]
  rw [Finset.sum_congr rfl this, Finset.sum_const, card_erase_of_mem (mem_univ w), card_univ,
    nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨w⟩)]
  push_cast
  ring

-- A sum over the voters split by a set of voters.
private theorem sum_ite_mem [Fintype V] [DecidableEq V] (T : Finset V) (x y : ℝ) :
    ∑ v, (if v ∈ T then x else y) = T.card * x + (Fintype.card V - T.card) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => v ∈ T)
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, card_univ] at h
  have : ((univ.filter fun v => v ∉ T).card : ℝ) = Fintype.card V - T.card := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast h
  rw [this]

/-! ### Random dictatorship attains `3 - 2 / n` -/

-- One voter `w` halfway between `a` and `b`, every other voter at `a`, and every other
-- candidate far away.
private noncomputable def tightMetric [DecidableEq V] [DecidableEq C] (w : V) (a b : C) :
    PseudoMetric (V ⊕ C) ℝ :=
  lineMetric fun p => match p with
    | .inl v => if v = w then 1 else 0
    | .inr c => if c = a then 0 else if c = b then 2 else 10

private noncomputable def tightProfile [Fintype C] [DecidableEq V] [DecidableEq C] (w : V)
    (a b : C) : Profile C V :=
  fun v => if v = w then rankFirst b a else rankFirst a b

private theorem isConsistent_tight [Fintype C] [DecidableEq V] [DecidableEq C] (w : V) (a b : C) :
    IsConsistent (tightProfile w a b) (tightMetric w a b) := by
  intro v x y h
  simp only [tightMetric, lineMetric_apply] at h
  simp only [tightProfile]
  split_ifs with hv <;> rw [rankFirst_lt_iff] <;> simp only [hv, ite_true, ite_false] at h <;>
    simp only [rankScore] <;> split_ifs at h ⊢ <;>
    first | omega | norm_num at h

private theorem socialCost_tight [Fintype V] [DecidableEq V] [DecidableEq C] (w : V) (a b c : C) :
    socialCost (tightMetric w a b) c = if c = a then (1 : ℝ) else
      if c = b then 2 * (Fintype.card V : ℝ) - 1 else 10 * (Fintype.card V : ℝ) - 1 := by
  simp only [socialCost, tightMetric, lineMetric_apply]
  have h : ∀ v : V, |(if v = w then (1 : ℝ) else 0) -
      (if c = a then 0 else if c = b then 2 else 10)| =
      if v = w then |1 - (if c = a then (0 : ℝ) else if c = b then 2 else 10)|
      else |0 - (if c = a then (0 : ℝ) else if c = b then 2 else 10)| := fun v => by
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun v _ => h v, sum_ite_eq_add]
  split_ifs <;> norm_num <;> ring

-- Random dictatorship's distortion is at least `3 - 2 / n` when there are at least two candidates.
private theorem le_randomizedDistortion_randomDictatorship [Fintype V] [Nonempty V]
    [Fintype C] [Nontrivial C] :
    ENNReal.ofReal (3 - 2 / Fintype.card V) ≤
      randomizedDistortion (randomDictatorship (V := V) (C := C)) := by
  classical
  obtain ⟨w⟩ := ‹Nonempty V›
  obtain ⟨a, b, hab⟩ := exists_pair_ne C
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hsc := socialCost_tight w a b
  have h1 : socialCost (tightMetric w a b) a = 1 := by
    rw [hsc]
    simp
  have ho : ∀ c, socialCost (tightMetric w a b) a ≤ socialCost (tightMetric w a b) c := by
    intro c
    rw [h1, hsc]
    split_ifs <;> linarith
  refine le_iSup_of_le (tightProfile w a b) (le_iSup_of_le (tightMetric w a b)
    (le_iSup_of_le (isConsistent_tight w a b) ?_))
  rw [iInf_ofReal_socialCost ho, sum_randomDictatorship_mul,
    sum_inv_mul_ofReal _ fun v => socialCost_nonneg _ _]
  have hfc : ∀ v, firstChoice (tightProfile w a b v) = if v = w then b else a := fun v => by
    simp only [tightProfile]
    split_ifs <;> exact firstChoice_rankFirst _ _
  have hsum : ∑ v, socialCost (tightMetric w a b) (firstChoice (tightProfile w a b v)) =
      3 * Fintype.card V - 2 := by
    simp only [hfc]
    have : ∀ v : V, socialCost (tightMetric w a b) (if v = w then b else a) =
        if v = w then 2 * (Fintype.card V : ℝ) - 1 else 1 := fun v => by
      split_ifs with hv
      · rw [hsc]
        simp [hab.symm]
      · rw [hsc]
        simp
    rw [Finset.sum_congr rfl fun v _ => this v, sum_ite_eq_add]
    ring
  have hn0 : (0 : ℝ) < Fintype.card V := by linarith
  have hc : costRatio (ENNReal.ofReal ((3 * Fintype.card V - 2) / Fintype.card V))
      (ENNReal.ofReal 1) = ENNReal.ofReal ((3 * Fintype.card V - 2) / Fintype.card V) := by
    simp [costRatio]
  rw [hsum, h1, hc]
  apply le_of_eq
  congr 1
  field_simp

/-! ### Lower bounds with two candidates -/

-- With two candidates: the voters of `T` halfway between `x` and the other candidate, the others
-- at the other candidate.
private noncomputable def splitMetric [DecidableEq V] [DecidableEq C] (T : Finset V) (x : C) :
    PseudoMetric (V ⊕ C) ℝ :=
  lineMetric fun p => match p with
    | .inl v => if v ∈ T then 1 else 2
    | .inr c => if c = x then 0 else 2

private theorem isConsistent_split [DecidableEq V] [DecidableEq C] {σ : Profile C V}
    {T : Finset V} {x : C}
    (h : ∀ v, v ∉ T → ∀ c, c ≠ x → (σ v).lt c x) : IsConsistent σ (splitMetric T x) := by
  intro v c c' hlt
  simp only [splitMetric, lineMetric_apply] at hlt
  by_cases hv : v ∈ T
  · simp only [hv, ite_true] at hlt
    split_ifs at hlt <;> norm_num at hlt
  · simp only [hv, ite_false] at hlt
    by_cases h1 : c = x
    · simp only [h1, ite_true] at hlt
      split_ifs at hlt <;> norm_num at hlt
    · by_cases h2 : c' = x
      · rw [h2]
        exact h v hv c h1
      · simp only [h1, h2, ite_false] at hlt
        norm_num at hlt

private theorem socialCost_split_self [Fintype V] [DecidableEq V] [DecidableEq C] (T : Finset V)
    (x : C) : socialCost (splitMetric T x) x = 2 * Fintype.card V - T.card := by
  simp only [socialCost, splitMetric, lineMetric_apply, ite_true, sub_zero]
  have : ∀ v : V, |(if v ∈ T then (1 : ℝ) else 2)| = if v ∈ T then 1 else 2 := fun v => by
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl fun v _ => this v, sum_ite_mem]
  ring

private theorem socialCost_split_of_ne [Fintype V] [DecidableEq V] [DecidableEq C]
    (T : Finset V) {x c : C} (hc : c ≠ x) : socialCost (splitMetric T x) c = T.card := by
  simp only [socialCost, splitMetric, lineMetric_apply, hc, ite_false]
  have : ∀ v : V, |(if v ∈ T then (1 : ℝ) else 2) - 2| = if v ∈ T then 1 else 0 := fun v => by
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl fun v _ => this v, sum_ite_mem]
  ring

-- Two candidates, and half of an even number of voters.
private theorem exists_two_and_half [Fintype V] [Fintype C] [DecidableEq C]
    (hV : Even (Fintype.card V))
    (hC : Fintype.card C = 2) :
    ∃ a b : C, a ≠ b ∧ (univ : Finset C) = {a, b} ∧ (∀ c, c = a ∨ c = b) ∧
      ∃ S : Finset V, 2 * S.card = Fintype.card V := by
  classical
  obtain ⟨a, b, hab, hu⟩ :=
    Finset.card_eq_two.mp (by rw [card_univ, hC] : (univ : Finset C).card = 2)
  refine ⟨a, b, hab, hu, fun c => ?_, ?_⟩
  · have : c ∈ ({a, b} : Finset C) := hu ▸ mem_univ c
    simpa using this
  · obtain ⟨k, hk⟩ := hV
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset V)) (n := k)
      (by rw [card_univ]; omega)
    exact ⟨S, by omega⟩

-- The profile in which the voters of `S` rank `a` first and the others rank `b` first.
private noncomputable def halfProfile [Fintype C] [DecidableEq V] [DecidableEq C] (S : Finset V)
    (a b : C) : Profile C V :=
  fun v => if v ∈ S then rankFirst a b else rankFirst b a

private theorem halfProfile_lt_of_mem [Fintype C] [DecidableEq V] [DecidableEq C] {S : Finset V}
    {a b : C} (hab : a ≠ b) {v : V} (hv : v ∈ S) : (halfProfile S a b v).lt a b := by
  simp only [halfProfile, hv, ite_true]
  rw [rankFirst_lt_iff]
  simp [rankScore, hab.symm]

private theorem halfProfile_lt_of_notMem [Fintype C] [DecidableEq V] [DecidableEq C]
    {S : Finset V} {a b : C} (hab : a ≠ b) {v : V} (hv : v ∉ S) :
    (halfProfile S a b v).lt b a := by
  simp only [halfProfile, hv, ite_false]
  rw [rankFirst_lt_iff]
  simp [rankScore, hab]

-- The real least social cost when a candidate attains the bound `k`.
private theorem iInf_socialCost_eq [Fintype V] {d : PseudoMetric (V ⊕ C) ℝ} {k : ℝ}
    {y : C} (hy : socialCost d y = k) (hk : ∀ c, k ≤ socialCost d c) :
    (⨅ c, socialCost d c) = k :=
  haveI : Nonempty C := ⟨y⟩
  le_antisymm (hy ▸ ciInf_le ⟨0, fun _ ⟨c, hc⟩ => hc ▸ socialCost_nonneg d c⟩ y) (le_ciInf hk)

-- A rule's choice at three times the least social cost bounds its distortion and the `ε` form.
private theorem ratio_three [Fintype V] (f : Profile C V → C) {σ : Profile C V}
    {d : PseudoMetric (V ⊕ C) ℝ} (hd : IsConsistent σ d) {k : ℝ} (hk0 : 0 < k) {y : C}
    (hx : socialCost d (f σ) = 3 * k) (hy : socialCost d y = k)
    (hk : ∀ c, k ≤ socialCost d c) :
    (∀ ε > 0, (3 - ε) * ⨅ c, socialCost d c ≤ socialCost d (f σ)) ∧ 3 ≤ distortion f := by
  refine ⟨fun ε hε => ?_, ?_⟩
  · rw [iInf_socialCost_eq hy hk, hx]
    nlinarith
  · refine le_iSup_of_le σ (le_iSup_of_le d (le_iSup_of_le hd ?_))
    rw [iInf_ofReal_socialCost (o := y) fun c => hy ▸ hk c, hx, hy]
    have hne : ENNReal.ofReal k ≠ 0 := by simpa using hk0
    have hc : costRatio (ENNReal.ofReal (3 * k)) (ENNReal.ofReal k) =
        ENNReal.ofReal (3 * k) / ENNReal.ofReal k := by
      simp [costRatio, hne]
    rw [hc, ← ENNReal.ofReal_div_of_pos hk0, mul_div_cancel_right₀ _ hk0.ne']
    simp

-- The expected social cost of a lottery on two candidates.
private theorem sum_two [Fintype C] [DecidableEq C] {a b : C} (hab : a ≠ b)
    (hu : (univ : Finset C) = {a, b}) (x : C → ℝ≥0∞) : ∑ c, x c = x a + x b := by
  rw [hu, Finset.sum_pair hab]

/-- **No deterministic voting rule has metric distortion below three.** Let $V$ be a finite set
of voters, of even positive size, and $C$ a set of two candidates. A pseudometric $d$ on the
disjoint union $V \sqcup C$ places the voters and candidates, and a ranking profile $\sigma$, in
which each voter $v$ ranks the candidates by a strict total order $\succ_v$, is consistent with
$d$ if $d(v, a) < d(v, b)$ implies $a \succ_v b$. The social cost of a candidate $c$ is
$\mathrm{SC}(c, d) = \sum_{v \in V} d(v, c)$. A deterministic voting rule $f$ chooses a candidate
$f(\sigma)$ for each profile, and its distortion $\mathrm{dist}(f)$ is the supremum, over the
profiles $\sigma$ and the pseudometrics $d$ consistent with them, of
$\mathrm{SC}(f(\sigma), d) / \min_c \mathrm{SC}(c, d)$, in $[0, \infty]$, with $0/0 = 1$ and
$x/0 = \infty$ for $x > 0$. Then for every deterministic voting rule $f$ and every
$\varepsilon > 0$ there are a profile $\sigma$ and a pseudometric $d$ consistent with it for which
$\mathrm{SC}(f(\sigma), d) \ge (3 - \varepsilon) \min_c \mathrm{SC}(c, d)$, and
$\mathrm{dist}(f) \ge 3$.

Source: derived here, for Theorem 4 and its proof of E. Anshelevich, O. Bhardwaj, E. Elkind,
J. Postl and P. Skowron, *Approximating optimal social choice under metric preferences*,
Artificial Intelligence 264 (2018) 27–51 (the accepted manuscript, read on the Oxford University
Research Archive), Section 3 (p. 8 of the manuscript), which are stated there for voting rules
defined on every election: the proof takes two alternatives, each ranked first by half of the
agents, places the agents who rank the rule's choice first near the midpoint, at a perturbation
$\varepsilon > 0$ towards the choice, and the other agents at the other alternative, and the ratio
approaches $3$ as $\varepsilon \to 0$. -/
theorem three_le_distortion [Fintype V] (hV : Even (Fintype.card V))
    (hV0 : 0 < Fintype.card V) (hC : Nat.card C = 2) (f : Profile C V → C) :
    (∀ ε > 0, ∃ (σ : Profile C V) (d : PseudoMetric (V ⊕ C) ℝ), IsConsistent σ d ∧
        (3 - ε) * ⨅ c, socialCost d c ≤ socialCost d (f σ)) ∧
      3 ≤ distortion f := by
  classical
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite C
  obtain ⟨a, b, hab, -, hall, S, hS⟩ :=
    exists_two_and_half hV (by rwa [Nat.card_eq_fintype_card] at hC)
  set σ := halfProfile S a b
  have hk0 : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hn : (Fintype.card V : ℝ) = 2 * S.card := by exact_mod_cast hS.symm
  have hSc : ((univ \ S).card : ℝ) = S.card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ]
    have : S.card ≤ Fintype.card V := by omega
    push_cast [this]
    linarith
  -- in both cases the rule's choice has social cost `3 k` and the other candidate `k`
  have key : ∃ (d : PseudoMetric (V ⊕ C) ℝ) (y : C), IsConsistent σ d ∧
      socialCost d (f σ) = 3 * S.card ∧ socialCost d y = S.card ∧
      ∀ c, (S.card : ℝ) ≤ socialCost d c := by
    rcases hall (f σ) with hfa | hfb
    · refine ⟨splitMetric S a, b, isConsistent_split fun v hv c hc => ?_, ?_, ?_, fun c => ?_⟩
      · rcases hall c with rfl | rfl
        · exact absurd rfl hc
        · exact halfProfile_lt_of_notMem hab hv
      · rw [hfa, socialCost_split_self, hn]
        ring
      · exact socialCost_split_of_ne S hab.symm
      · rcases hall c with rfl | rfl
        · rw [socialCost_split_self, hn]
          linarith
        · rw [socialCost_split_of_ne S hab.symm]
    · refine ⟨splitMetric (univ \ S) b, a, isConsistent_split fun v hv c hc => ?_, ?_, ?_,
        fun c => ?_⟩
      · have hvS : v ∈ S := by simpa using hv
        rcases hall c with rfl | rfl
        · exact halfProfile_lt_of_mem hab hvS
        · exact absurd rfl hc
      · rw [hfb, socialCost_split_self, hn, hSc]
        ring
      · rw [socialCost_split_of_ne _ hab, hSc]
      · rcases hall c with rfl | rfl
        · rw [socialCost_split_of_ne _ hab, hSc]
        · rw [socialCost_split_self, hn, hSc]
          linarith
  obtain ⟨d, y, hd, hx, hy, hk⟩ := key
  have := ratio_three f hd hk0 hx hy hk
  exact ⟨fun ε hε => ⟨σ, d, hd, this.1 ε hε⟩, this.2⟩

-- Every randomized rule has distortion at least `2` with two candidates and half of the voters
-- ranking each first.
private theorem two_le_randomizedDistortion [Fintype V] [Fintype C] (hV : Even (Fintype.card V))
    (hV0 : 0 < Fintype.card V) (hC : Fintype.card C = 2) (f : Profile C V → PMF C) :
    2 ≤ randomizedDistortion f := by
  classical
  obtain ⟨a, b, hab, hu, hall, S, hS⟩ := exists_two_and_half hV hC
  set σ := halfProfile S a b
  have hk0 : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hn : (Fintype.card V : ℝ) = 2 * S.card := by exact_mod_cast hS.symm
  have hSc : ((univ \ S).card : ℝ) = S.card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ]
    have : S.card ≤ Fintype.card V := by omega
    push_cast [this]
    linarith
  set k : ℝ := (S.card : ℝ)
  have hne : ENNReal.ofReal k ≠ 0 := by simpa using hk0
  have h3 : ENNReal.ofReal (3 * k) = 3 * ENNReal.ofReal k := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    simp
  -- the ratio when the candidate `x` costs `3 k` and the other one `k`
  have hratio : ∀ (d : PseudoMetric (V ⊕ C) ℝ) (x y : C), IsConsistent σ d →
      socialCost d x = 3 * k → socialCost d y = k → (∀ c, k ≤ socialCost d c) →
      (∑ c, f σ c * ENNReal.ofReal (socialCost d c)) = ENNReal.ofReal k * (f σ y + 3 * f σ x) →
      f σ y + 3 * f σ x ≤ randomizedDistortion f := by
    intro d x y hd hx hy hk hE
    refine le_iSup_of_le σ (le_iSup_of_le d (le_iSup_of_le hd ?_))
    rw [iInf_ofReal_socialCost (o := y) fun c => hy ▸ hk c, hy, hE]
    have hc : costRatio (ENNReal.ofReal k * (f σ y + 3 * f σ x)) (ENNReal.ofReal k) =
        ENNReal.ofReal k * (f σ y + 3 * f σ x) / ENNReal.ofReal k := by
      simp [costRatio, hne]
    rw [hc, mul_comm (ENNReal.ofReal k), ENNReal.mul_div_cancel_right hne ENNReal.ofReal_ne_top]
  -- `a` optimal: the voters ranking `b` first halfway, the others at `a`
  have h1 : f σ a + 3 * f σ b ≤ randomizedDistortion f := by
    refine hratio (splitMetric (univ \ S) b) b a (isConsistent_split fun v hv c hc => ?_) ?_ ?_
      (fun c => ?_) ?_
    · have hvS : v ∈ S := by simpa using hv
      rcases hall c with rfl | rfl
      · exact halfProfile_lt_of_mem hab hvS
      · exact absurd rfl hc
    · rw [socialCost_split_self, hn, hSc]
      ring
    · rw [socialCost_split_of_ne _ hab, hSc]
    · rcases hall c with rfl | rfl
      · rw [socialCost_split_of_ne _ hab, hSc]
      · rw [socialCost_split_self, hn, hSc]
        linarith
    · rw [sum_two hab hu, socialCost_split_of_ne _ hab, socialCost_split_self, hn, hSc,
        show 2 * (2 * k) - k = 3 * k by ring, h3]
      ring
  -- `b` optimal: the voters ranking `a` first halfway, the others at `b`
  have h2 : f σ b + 3 * f σ a ≤ randomizedDistortion f := by
    refine hratio (splitMetric S a) a b (isConsistent_split fun v hv c hc => ?_) ?_ ?_
      (fun c => ?_) ?_
    · rcases hall c with rfl | rfl
      · exact absurd rfl hc
      · exact halfProfile_lt_of_notMem hab hv
    · rw [socialCost_split_self, hn]
      ring
    · exact socialCost_split_of_ne S hab.symm
    · rcases hall c with rfl | rfl
      · rw [socialCost_split_self, hn]
        linarith
      · rw [socialCost_split_of_ne S hab.symm]
    · rw [sum_two hab hu, socialCost_split_self, socialCost_split_of_ne S hab.symm, hn,
        show 2 * (2 * k) - k = 3 * k by ring, h3]
      ring
  have hp : f σ a + f σ b = 1 := by
    rw [← sum_two hab hu (f σ)]
    have := (f σ).tsum_coe
    rwa [tsum_fintype] at this
  by_contra hlt
  push Not at hlt
  have hs := ENNReal.add_lt_add (h1.trans_lt hlt) (h2.trans_lt hlt)
  have : f σ a + 3 * f σ b + (f σ b + 3 * f σ a) = 4 * (f σ a + f σ b) := by ring
  rw [this, hp] at hs
  norm_num at hs

/-- **Random dictatorship has metric distortion 3 - 2/n.** Let $V$ be a finite nonempty set of
$n$ voters and $C$ a finite set of at least two candidates. A pseudometric $d$ on the disjoint
union $V \sqcup C$ places the voters and candidates, and a ranking profile $\sigma$, in which each
voter $v$ ranks the candidates by a strict total order $\succ_v$, is consistent with $d$ if
$d(v, a) < d(v, b)$ implies $a \succ_v b$. The social cost of a candidate $c$ is
$\mathrm{SC}(c, d) = \sum_{v \in V} d(v, c)$. A randomized voting rule $f$ assigns to each profile
$\sigma$ a probability distribution $f(\sigma)$ on $C$, and its distortion is the supremum, over
the profiles $\sigma$ and the pseudometrics $d$ consistent with them, of
$\sum_c f(\sigma)(c)\, \mathrm{SC}(c, d) / \min_c \mathrm{SC}(c, d)$, in $[0, \infty]$, with
$0/0 = 1$ and $x/0 = \infty$ for $x > 0$. Random dictatorship picks a voter uniformly at random and
outputs the candidate that this voter ranks first. Then:

1. random dictatorship has distortion exactly $3 - \tfrac{2}{n}$;
2. if $n$ is even and there are exactly two candidates, every randomized voting rule has
   distortion at least $2$.

Source: derived here, for Theorems 1 and 5, both with $\alpha = 1$, and the example in the proof
of Theorem 5 of E. Anshelevich and J. Postl, *Randomized social choice functions under metric
preferences*, Journal of Artificial Intelligence Research 58 (2017) 797–827 (the published
article, read on the journal's site), Section 3 (pp. 806 and 809), which are stated there for
$\alpha$-decisive metric spaces, in which every agent's distance to her first choice is at most
$\alpha$ times her distance to her second choice, general metrics being the case $\alpha = 1$:
Theorem 5 bounds the distortion of random dictatorship by $2 + \alpha - 2|W^*|/n$, for the least
positive number $|W^*|$ of agents who rank an alternative first, the example attains this bound on
two alternatives, and Theorem 1 bounds the distortion of every randomized rule below by
$1 + \alpha$, on two alternatives and an even number of agents. -/
theorem randomizedDistortion_randomDictatorship [Fintype V] [Nonempty V] [Fintype C]
    [Nontrivial C] :
    randomizedDistortion (randomDictatorship (V := V) (C := C)) =
        ENNReal.ofReal (3 - 2 / Fintype.card V) ∧
      (Even (Fintype.card V) → Fintype.card C = 2 →
        ∀ f : Profile C V → PMF C, 2 ≤ randomizedDistortion f) :=
  ⟨le_antisymm randomizedDistortion_randomDictatorship_le
      le_randomizedDistortion_randomDictatorship,
    fun hV hC f => two_le_randomizedDistortion hV Fintype.card_pos hC f⟩

end MathlibExt.GameTheory.SocialChoice.MetricDistortionBounds
