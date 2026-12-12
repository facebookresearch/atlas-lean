/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.NestedModelAIC
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# AIC search over nested feature sets

Jansen et al. (2022), doi:10.1371/journal.pcbi.1010112, search configurations of a fixed finite
set of screened, signed cytokine edges. Here the features may have any type. The input to the
search is the attained deviance of each configuration, not a local optimizer. The results concern
AIC values, not uniqueness of the minimizing configuration.

The fixed-size pass prunes removal blocks before forming replacement sets. When a surviving
strict improvement exists, `restart` uses `Classical.choose` on that existence proof. The
optimality theorems concern this selector; they do not quantify over other selection rules.
Redundant cached bounds on supersets (step 6) need not be used. Figure 4 initializes at positive
sizes and visits the proper positive sizes. The last comparison with the empty model is separate.
-/

@[expose] public section

namespace NestedModel

open scoped NNReal

/-- Suppose `logL w η` is the finite log-likelihood for nonnegative feature weights, with nuisance
parameters `η` common to all configurations. If for each `S`,
`D S` is the attained least value of `-2 * logL w η` with all weights outside `S` zero, then
`D` is antitone. Weights inside `S` may be zero; nesting concerns the free parameters, not the
exact support at an optimum.

Sources: Jansen et al. (2022), Eqs. (1)–(4) and Remark 1, doi:10.1371/journal.pcbi.1010112. -/
theorem antitone_of_fitted_logLikelihood {E : Type*} {H : Type*} (logL : (E → ℝ≥0) → H → ℝ)
    (D : Finset E → ℝ) (hfit : ∀ S, IsLeast
      {r : ℝ | ∃ (w : E → ℝ≥0) (η : H), (∀ e ∉ S, w e = 0) ∧ -2 * logL w η = r} (D S)) :
    Antitone D := by
  intro S T hST
  obtain ⟨w, η, hw, hr⟩ := (hfit S).1
  exact (hfit T).2 ⟨w, η, fun e he => hw e (fun h => he (hST h)), hr⟩

/-- For finite feature universe `O`, initial model `I`, incumbent `B` and deviance `D`, form the
union of the exchange blocks whose removal set `T ⊆ I` is not essential. Each block replaces
`T` with exactly `T.card` features from outside `I` but within `O`.

Sources: Jansen et al. (2022), Remark 3, Definition 4 and Procedure Ω, steps 2–5,
doi:10.1371/journal.pcbi.1010112. -/
noncomputable def exchangePool {E : Type*} [DecidableEq E]
    (D : Finset E → ℝ) (O I B : Finset E) : Finset (Finset E) := by
  classical
  exact (I.powerset.filter (fun T => ¬ Essential D O I B T)).biUnion fun T =>
    ((O \ I).powersetCard T.card).image fun R => R ∪ (I \ T)

private theorem mem_exchangePool_of_improves {E : Type*} [DecidableEq E]
    {D : Finset E → ℝ} (hD : Antitone D)
    {O I B W : Finset E} (hW : W ⊆ O) (hc : W.card = I.card) (h : aic D W < aic D B) :
    W ∈ exchangePool D O I B := by
  classical
  obtain ⟨T, hT, R, hR, hk, hrepr⟩ := exists_exchange hW hc
  have havoid : W ⊆ O \ T := by
    intro e he
    refine Finset.mem_sdiff.mpr ⟨hW he, fun het => ?_⟩
    rw [← hrepr] at he
    rcases Finset.mem_union.mp he with hr | hi
    · exact (Finset.mem_sdiff.mp (hR hr)).2 (hT het)
    · exact (Finset.mem_sdiff.mp hi).2 het
  have hn : ¬ Essential D O I B T := by
    intro hess
    have hb := hess.cutoff_le hD havoid
    rw [← hc] at hb
    unfold aic at h
    unfold cutoff at hb
    linarith
  exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, hn⟩,
    Finset.mem_image.mpr ⟨R, Finset.mem_powersetCard.mpr ⟨hR, hk⟩, hrepr⟩⟩

/-- With fuel `k`, candidate set `todo`, initial model `I`, incumbent `B`, deviance `D` and
universe `O`, stop at `B` if fuel is zero or if no candidate in the surviving exchange pool
strictly improves on `B`. Otherwise `Classical.choose` selects a witness of that existence
statement. Erase that witness from `todo` and restart with it as initial model and incumbent,
using one less unit of fuel.

Sources: Jansen et al. (2022), Procedure Ω, steps 7–13, doi:10.1371/journal.pcbi.1010112;
finite fuel and erasure of accepted models are used here to implement the restart. -/
noncomputable def restart {E : Type*} [DecidableEq E] (D : Finset E → ℝ) (O : Finset E) :
    ℕ → Finset (Finset E) → Finset E → Finset E → Finset E
  | 0, _, _, B => B
  | k + 1, todo, I, B => by
    classical
    exact if h : ∃ W ∈ todo, W ∈ exchangePool D O I B ∧ aic D W < aic D B then
      restart D O k (todo.erase h.choose) h.choose h.choose else B

-- Each accepted model is erased from the remaining set. Strict decrease makes revisiting it
-- unnecessary. Thus one unit of fuel per initially available model suffices even with restarts.
private theorem restart_spec {E : Type*} [DecidableEq E]
    {D : Finset E → ℝ} (hD : Antitone D) (O : Finset E) (k : ℕ)
    (todo : Finset (Finset E)) (I B : Finset E) (hk : todo.card ≤ k)
    (ht : ∀ W ∈ todo, W ⊆ O ∧ W.card = I.card) :
    let Z := restart D O k todo I B
    (Z = B ∨ Z ∈ todo) ∧ aic D Z ≤ aic D B ∧ ∀ W ∈ todo, aic D Z ≤ aic D W := by
  classical
  induction k generalizing todo I B with
  | zero =>
    have he : todo = ∅ := Finset.card_eq_zero.mp (by omega)
    subst todo
    simp [restart]
  | succ k ih =>
    by_cases h : ∃ W ∈ todo, W ∈ exchangePool D O I B ∧ aic D W < aic D B
    · simp only [restart, dite_eq_left h]
      obtain ⟨hw, _, himp⟩ := h.choose_spec
      have hsize : (todo.erase h.choose).card ≤ k := by
        rw [Finset.card_erase_of_mem hw]
        omega
      obtain ⟨hz, hle, hall⟩ := ih (todo.erase h.choose) h.choose h.choose hsize (by
        intro W hW
        obtain ⟨hsub, hc⟩ := ht W (Finset.mem_of_mem_erase hW)
        exact ⟨hsub, hc.trans (ht _ hw).2.symm⟩)
      refine ⟨Or.inr (hz.elim (fun he => he.symm ▸ hw) Finset.mem_of_mem_erase),
        hle.trans himp.le, fun W hW => ?_⟩
      by_cases he : W = h.choose
      · simpa only [he] using hle
      · exact hall W (Finset.mem_erase.mpr ⟨he, hW⟩)
    · simp only [restart, dite_eq_right h]
      refine ⟨Or.inl (by simp), le_rfl, fun W hW => le_of_not_gt fun himp => ?_⟩
      exact h ⟨W, hW, mem_exchangePool_of_improves hD (ht W hW).1 (ht W hW).2 himp, himp⟩

/-- At initial configuration `I` and incumbent `B`, a size-`I.card` pass on finite `O` removes
essential exchange blocks. If a strict AIC improvement remains, it restarts at the witness
selected by `Classical.choose`; otherwise it returns the incumbent. The fuel is the number of
subsets of `O` of that size, and previously accepted configurations are removed.

Sources: Jansen et al. (2022), Procedure Ω, steps 1–13, doi:10.1371/journal.pcbi.1010112. -/
noncomputable def omegaPass {E : Type*} [DecidableEq E]
    (D : Finset E → ℝ) (O I B : Finset E) : Finset E :=
  let todo := O.powersetCard I.card
  restart D O todo.card todo I B

/-- For antitone deviance `D`, any finite feature universe `O`, initial configuration `I` and
incumbent `B`, the pass returns `B` or a size-`I.card` subset of `O`. Its AIC is no greater than
that of `B` and of every size-`I.card` subset of `O`, including when strict updates retain a tie.

Sources: Jansen et al. (2022), Lemmas 1–2 and Procedure Ω, doi:10.1371/journal.pcbi.1010112. -/
theorem omegaPass_spec {E : Type*} [DecidableEq E]
    {D : Finset E → ℝ} (hD : Antitone D) (O I B : Finset E) :
    let Z := omegaPass D O I B
    (Z = B ∨ Z ∈ O.powersetCard I.card) ∧ aic D Z ≤ aic D B ∧
      ∀ W ∈ O.powersetCard I.card, aic D Z ≤ aic D W :=
  restart_spec hD O _ _ I B le_rfl fun _ h => Finset.mem_powersetCard.mp h

private theorem fold_bounds {α β : Type*} (score : β → ℝ) (valid : β → Prop)
    (covers : α → β → Prop) (f : β → α → β) (xs : List α) (b : β) (hb : valid b)
    (step : ∀ x ∈ xs, ∀ z, valid z → valid (f z x) ∧ score (f z x) ≤ score z ∧
      ∀ w, covers x w → score (f z x) ≤ score w) :
    valid (xs.foldl f b) ∧ score (xs.foldl f b) ≤ score b ∧
      ∀ x ∈ xs, ∀ w, covers x w → score (xs.foldl f b) ≤ score w := by
  induction xs generalizing b with
  | nil => simp [hb]
  | cons x xs ih =>
    obtain ⟨hx, hs, hw⟩ := step x (by simp) b hb
    obtain ⟨hz, hle, hall⟩ := ih (f b x) hx (fun y hy => step y (List.mem_cons_of_mem _ hy))
    refine ⟨hz, hle.trans hs, fun y hy w hc => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hle.trans (hw w hc)
    · exact hall y hy w hc

private theorem pass_bounds {E : Type*} [DecidableEq E]
    {D : Finset E → ℝ} (hD : Antitone D) (O I B : Finset E)
    (hI : I.Nonempty ∧ I ⊆ O) (hB : B.Nonempty ∧ B ⊆ O) :
    let Z := omegaPass D O I B
    (Z.Nonempty ∧ Z ⊆ O) ∧ aic D Z ≤ aic D B ∧
      ∀ W, W ∈ O.powersetCard I.card → aic D Z ≤ aic D W := by
  obtain ⟨hz, hb, hw⟩ := omegaPass_spec hD O I B
  refine ⟨?_, hb, hw⟩
  rcases hz with he | hmem
  · simpa only [he] using hB
  · obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hmem
    exact ⟨Finset.card_pos.mp (hc.symm ▸ hI.1.card_pos), hsub⟩

/-- Search from the cheapest of the full model `O` and a list of initial feature sets.
First run Procedure Ω at the incumbent's own size, then from each initial model in list order.
Figure 4 uses one top-weight initial model per proper positive size in increasing order. This
definition allows arbitrary initial lists; `selectNonempty_spec` gives the coverage conditions.

Sources: Jansen et al. (2022), Method, Fig. 4 and Procedure Ω, doi:10.1371/journal.pcbi.1010112. -/
noncomputable def selectNonempty {E : Type*} [DecidableEq E] (D : Finset E → ℝ) (O : Finset E)
    (initials : List (Finset E)) : Finset E :=
  let B := initials.foldl (minOn (aic D)) O
  initials.foldl (fun z I => omegaPass D O I z) (omegaPass D O B B)

/-- With antitone deviance, nonempty finite `O`, nonempty initial subsets of `O`, and at least
one such initial model of every size `0 < n < O.card`, the returned model is a nonempty subset
of `O` and its AIC is minimal among all nonempty subsets. Neither the order of the initials nor
the choice of initials among tied top-weight features affects this score guarantee.

Sources: Jansen et al. (2022), Method, Fig. 4 and Procedure Ω, doi:10.1371/journal.pcbi.1010112;
positive-size search domain made explicit here. -/
theorem selectNonempty_spec {E : Type*} [DecidableEq E]
    {D : Finset E → ℝ} (hD : Antitone D) {O : Finset E}
    (hO : O.Nonempty) (initials : List (Finset E))
    (hi : ∀ I ∈ initials, I.Nonempty ∧ I ⊆ O)
    (hc : ∀ n, 0 < n → n < O.card → ∃ I ∈ initials, I.card = n) :
    let Z := selectNonempty D O initials
    (Z.Nonempty ∧ Z ⊆ O) ∧ ∀ W ⊆ O, W.Nonempty → aic D Z ≤ aic D W := by
  let valid := fun W : Finset E => W.Nonempty ∧ W ⊆ O
  have ho : valid O := ⟨hO, fun _ h => h⟩
  let B := initials.foldl (minOn (aic D)) O
  obtain ⟨hb, hbO, -⟩ := fold_bounds (aic D) valid (fun I W => W = I) (minOn (aic D)) initials O ho
    (by
      intro I hI z hz
      refine ⟨?_, apply_minOn_le_left, fun w he => ?_⟩
      · rcases minOn_eq_or (f := aic D) (x := z) (y := I) with he | he
        · rw [he]; exact hz
        · rw [he]; exact hi I hI
      · subst w
        exact apply_minOn_le_right)
  obtain ⟨hp, hpb, -⟩ := pass_bounds hD O B B hb hb
  obtain ⟨hz, hzp, hall⟩ := fold_bounds (aic D) valid
    (fun I W => W ∈ O.powersetCard I.card) (fun z I => omegaPass D O I z) initials
    (omegaPass D O B B) hp (fun I hI z h => pass_bounds hD O I z (hi I hI) h)
  refine ⟨hz, fun W hW hn => ?_⟩
  by_cases he : W.card = O.card
  · have heq := Finset.eq_of_subset_of_card_le hW he.ge
    rw [heq]
    calc
      _ ≤ aic D (omegaPass D O B B) := hzp
      _ ≤ aic D B := hpb
      _ ≤ aic D O := hbO
  · obtain ⟨I, hI, hsize⟩ := hc W.card hn.card_pos (lt_of_le_of_ne (Finset.card_le_card hW) he)
    exact hall I hI W (Finset.mem_powersetCard.mpr ⟨hW, hsize.symm⟩)

/-- For a nonempty finite feature universe compare the output of the positive-size search with the
empty model, replacing it only on strict improvement; for the empty universe return `∅`.

Sources: Derived here from the positive-size search of Jansen et al. (2022), Fig. 4 and Eq. (4),
doi:10.1371/journal.pcbi.1010112. The final zero-size comparison is an addition. -/
noncomputable def selectAll {E : Type*} [DecidableEq E]
    (D : Finset E → ℝ) (O : Finset E) (initials : List (Finset E)) :
    Finset E := if O = ∅ then ∅ else minOn (aic D) (selectNonempty D O initials) ∅

/-- Given antitone deviance, a finite feature universe `O` (possibly empty), nonempty initial
subsets of `O`, and coverage of each size `0 < n < O.card` by an initial model of that size,
the repaired result is a subset of `O` of minimum AIC over **all** subsets, ties included.

Sources: Derived here from Jansen et al. (2022), Eq. (4), Fig. 4 and Procedure Ω,
doi:10.1371/journal.pcbi.1010112, by the additional comparison with the empty model. -/
theorem selectAll_spec {E : Type*} [DecidableEq E]
    {D : Finset E → ℝ} (hD : Antitone D) (O : Finset E)
    (initials : List (Finset E)) (hi : ∀ I ∈ initials, I.Nonempty ∧ I ⊆ O)
    (hc : ∀ n, 0 < n → n < O.card → ∃ I ∈ initials, I.card = n) :
    selectAll D O initials ⊆ O ∧ ∀ W ⊆ O, aic D (selectAll D O initials) ≤ aic D W := by
  by_cases he : O = ∅
  · subst O
    simp [selectAll]
  · obtain ⟨hz, hall⟩ := selectNonempty_spec hD (Finset.nonempty_of_ne_empty he) initials hi hc
    have h (W : Finset E) (hw : W ⊆ O) : W = ∅ ∨ aic D (selectNonempty D O initials) ≤ aic D W :=
      or_iff_not_imp_left.mpr fun hne => hall W hw (Finset.nonempty_of_ne_empty hne)
    rw [selectAll, ite_eq_right he]
    refine ⟨?_, fun W hw => ?_⟩
    · rcases minOn_eq_or (f := aic D) (x := selectNonempty D O initials) (y := ∅) with eq | eq
      · rw [eq]; exact hz.2
      · rw [eq]; exact Finset.empty_subset _
    · rcases h W hw with rfl | hle
      · exact apply_minOn_le_right
      · exact apply_minOn_le_left.trans hle

section TwoFeatures

/-- For response `(1,1)` and the two coordinate predictors indexed by `Bool`, the residual sum
of squares at coefficients `b` is `(1-b₀)² + (1-b₁)²`, with coefficients outside `S` set to zero.

Sources: Example derived here to test the search domain of Jansen et al. (2022), Fig. 4,
doi:10.1371/journal.pcbi.1010112. -/
noncomputable def twoFeatureRSS (S : Finset Bool) (b : Bool → ℝ) : ℝ :=
  (1 - if false ∈ S then b false else 0) ^ 2 + (1 - if true ∈ S then b true else 0) ^ 2

/-- For a subset `S` of the two coordinate predictors and response `(1,1)`, count one unit
of squared loss for each missing coordinate and zero for each included coordinate.

Sources: Example derived here for Jansen et al. (2022), Eq. (4) and Fig. 4,
doi:10.1371/journal.pcbi.1010112. -/
noncomputable def twoFeatureDistance (S : Finset Bool) : ℝ :=
  (if false ∈ S then 0 else 1) + (if true ∈ S then 0 else 1)

/-- For every subset of the two coordinate predictors, `twoFeatureDistance` is the attained
least residual sum of squares over all real coefficient pairs for response `(1,1)`.

Sources: Least-squares example derived here for Jansen et al. (2022), Eq. (4) and Fig. 4,
doi:10.1371/journal.pcbi.1010112. -/
theorem twoFeatureDistance_isLeast (S : Finset Bool) :
    IsLeast (Set.range (twoFeatureRSS S)) (twoFeatureDistance S) := by
  constructor
  · refine ⟨fun _ => 1, ?_⟩
    by_cases hf : false ∈ S <;> by_cases ht : true ∈ S <;>
      norm_num [twoFeatureRSS, twoFeatureDistance, hf, ht]
  · rintro _ ⟨b, rfl⟩
    have hf0 := sq_nonneg (1 - b false)
    have ht0 := sq_nonneg (1 - b true)
    by_cases hf : false ∈ S <;> by_cases ht : true ∈ S <;>
      norm_num [twoFeatureRSS, twoFeatureDistance, hf, ht] <;> linarith

private theorem twoFeatureDistance_antitone : Antitone twoFeatureDistance := by
  intro S T hST
  by_cases hsf : false ∈ S <;> by_cases hst : true ∈ S <;>
    by_cases htf : false ∈ T <;> by_cases htt : true ∈ T <;>
    first | exact False.elim (htf (hST hsf)) | exact False.elim (htt (hST hst)) |
      norm_num [twoFeatureDistance, hsf, hst, htf, htt]

/-- With both coordinate predictors available and `{false}` as the size-one initial model,
the AIC values for the empty model, each singleton, and the full model are respectively
`2, 3, 3, 4`. The positive-size search returns score `3`, strictly above the empty model;
the added comparison returns the empty model itself. The attained squared losses for `(1,1)` are
`2, 1, 1, 0`, not observations from a cytokine experiment.

Sources: Counterexample derived here to the all-subsets conclusion from the positive-size ranges
of Jansen et al. (2022), Fig. 4 and Procedure Ω, doi:10.1371/journal.pcbi.1010112. -/
theorem twoFeature_empty_model_omission :
    let O : Finset Bool := {false, true}
    let seeds : List (Finset Bool) := [{false}]
    let D := twoFeatureDistance
    (D ∅ = 2 ∧ D {false} = 1 ∧ D {true} = 1 ∧ D O = 0) ∧
    aic D ∅ = 2 ∧ aic D {false} = 3 ∧ aic D {true} = 3 ∧ aic D O = 4 ∧
      aic D (selectNonempty D O seeds) = 3 ∧ aic D ∅ < aic D (selectNonempty D O seeds) ∧
      selectAll D O seeds = ∅ := by
  let O : Finset Bool := {false, true}
  let seeds : List (Finset Bool) := [{false}]
  let D := twoFeatureDistance
  refine ⟨by norm_num [twoFeatureDistance], ?_⟩
  change aic D ∅ = 2 ∧ aic D {false} = 3 ∧ aic D {true} = 3 ∧ aic D O = 4 ∧ _
  have h0 : aic D ∅ = 2 := by norm_num [aic, D, twoFeatureDistance]
  have hf : aic D {false} = 3 := by norm_num [aic, D, twoFeatureDistance]
  have ht : aic D {true} = 3 := by norm_num [aic, D, twoFeatureDistance]
  have hO : aic D O = 4 := by norm_num [O, aic, D, twoFeatureDistance]
  have hOn : O.Nonempty := ⟨false, by simp [O]⟩
  have hi : ∀ I ∈ seeds, I.Nonempty ∧ I ⊆ O := by
    intro I hI
    have he : I = {false} := by simpa [seeds] using hI
    subst I
    decide
  have hc : ∀ n, 0 < n → n < O.card → ∃ I ∈ seeds, I.card = n := by
    intro n hp hn
    have h2 : O.card = 2 := by decide
    exact ⟨{false}, by simp [seeds], by simpa using (show 1 = n by omega)⟩
  obtain ⟨hz, hbest⟩ := selectNonempty_spec twoFeatureDistance_antitone hOn seeds hi hc
  have hub := hbest {false} (by decide) (by decide)
  have hcases : ∀ W : Finset Bool, W = ∅ ∨ W = {false} ∨ W = {true} ∨ W = O := by decide
  have hscore : aic D (selectNonempty D O seeds) = 3 := by
    rcases hcases (selectNonempty D O seeds) with he | he | he | he
    · exact (hz.1.ne_empty he).elim
    · simpa only [he] using hf
    · simpa only [he] using ht
    · change aic D (selectNonempty D O seeds) ≤ aic D {false} at hub
      rw [he, hO, hf] at hub
      norm_num at hub
  have hlt : aic D ∅ < aic D (selectNonempty D O seeds) := by rw [h0, hscore]; norm_num
  exact ⟨h0, hf, ht, hO, hscore, hlt, by
    change selectAll D O seeds = ∅
    rw [selectAll, ite_eq_right hOn.ne_empty, minOn_eq_right_of_lt hlt]⟩

end TwoFeatures

end NestedModel
