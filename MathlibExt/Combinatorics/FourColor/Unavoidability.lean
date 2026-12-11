/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/unavoidability.v` and `theories/proof/present.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present5
public import MathlibExt.Combinatorics.FourColor.Present6
public import MathlibExt.Combinatorics.FourColor.Present7
public import MathlibExt.Combinatorics.FourColor.Present8
public import MathlibExt.Combinatorics.FourColor.Present9
public import MathlibExt.Combinatorics.FourColor.Present10
public import MathlibExt.Combinatorics.FourColor.Present11
public import MathlibExt.Combinatorics.FourColor.Embed
public import MathlibExt.Combinatorics.FourColor.BirkhoffMinimal
import Mathlib.Tactic.IntervalCases

/-!
# Unavoidability

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, files
`unavoidability.v` and `present.v`): a minimal counterexample has a dart with a positive
discharge score, whose hub arity lies in `[5, 11]`; the seven presentations exclude each of
these arities, provided parts fitting a minimal counterexample are not reducible, that is,
provided no dart of a minimal counterexample fits the quiz tree of the configurations.

## Main statements

* `checkHyps_the`: the hypotheses `CheckHyps` of the presentation checker hold for
  `theRedpart` and `theDruleFork` when no dart of a minimal counterexample fits a quiz of the
  quiz tree.
* `no_qztFit_of_reducibility`: given `reducibility`, no dart of a minimal counterexample fits
  the quiz tree.
* `unavoidability`: given `reducibility`, there is no minimal counterexample.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Hypermap

/-- The source rule bounds of the hub arities `5` to `8` (the `check_dbound1` facts of Gonthier's
`unavoidability`). -/
theorem checkDbound1_theRedpart (n : ℕ) (h5 : 5 ≤ n) (h8 : n ≤ 8) :
    checkDbound1 theRedpart (theDruleFork n).1 (Part.pcons_ n) 5 = true := by
  interval_cases n <;> decide +kernel

/-- **The checker hypotheses** for `theRedpart` and `theDruleFork` (Gonthier's
`no_fit_the_redpart`, with the reducibility argument abstracted as `hqt`): if no dart of a
minimal counterexample fits the quiz tree `theQuizTree`, then `CheckHyps theRedpart theDruleFork`
holds. -/
theorem checkHyps_the
    (hqt : ∀ G : Hypermap, G.MinimalCounterExample → ∀ y : G.Dart, ¬ G.QztFit y theQuizTree) :
    CheckHyps theRedpart theDruleFork where
  red G hG x q hq := no_fit_theRedpart hG.toPlainCubicPentagonal (hqt G hG) hq x
  fork_eq := theDruleFork_eq
  geo G hG := hG.toPlainCubicPentagonal
  mirror G x hx := by
    refine ⟨hx.1.mirror, ?_⟩
    rw [dscore_mirror hx.1.toPlanarPlainCubicConnected.toPlainCubicConnected.toPlainCubic]
    exact hx.2

/-- **No quiz of the configurations fits a minimal counterexample** (Gonthier's
`no_fit_the_redpart`, its reducibility part): given `reducibility`, and the facts that the
configuration maps with a quiz are embeddable with a valid quiz (`hemb`, `hval`, Gonthier's
`embeddable_cfquiz` and `valid_cfquiz`), no dart of a minimal counterexample fits the quiz tree
`theQuizTree`: a fitting quiz would preembed a reducible configuration
(`not_embed_reducible`). -/
theorem no_qztFit_of_reducibility (hred : reducibility)
    (hemb : ∀ cf : Config, isQuizR (cfquiz cf) = true → (cfmap cf).map.Embeddable (cfring cf))
    (hval : ∀ cf : Config, isQuizR (cfquiz cf) = true →
      ∃ u, ValidQuiz (cfring cf) u (cfquiz cf))
    (G : Hypermap) (hG : G.MinimalCounterExample) (y : G.Dart) : ¬ G.QztFit y theQuizTree := by
  intro hy
  rw [← cfquizTree_theConfigs] at hy
  obtain ⟨cf, hcf, hR, hfit⟩ := exists_cfquiz_fit_of_qztFit
    hG.toPlanarPlainCubicConnected.toPlainCubicConnected.toPlainCubic hy
  have hcr : cfreducible cf := by
    obtain ⟨j, hj, hjcf⟩ := List.getElem_of_mem hcf
    exact hred j (Nat.zero_le j) hj cf (by rw [List.getElem?_eq_getElem hj, hjcf])
  have key : ∀ G' : Hypermap, G'.MinimalCounterExample → ∀ z : G'.Dart,
      G'.Fitqz z (cfquiz cf) → False := by
    intro G' hG' z hz
    obtain ⟨u, hu⟩ := hval cf hR
    have he := hemb cf hR
    exact not_embed_reducible hG' he (quiz_preembedding
      hG'.toPlanarPlainCubicConnected.toPlainCubicConnected.toPlainCubic
      he.toPlainQuasicubic hu hz) hcr
  rcases hfit with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact key G hG z hz
  · exact key G.mirror hG.mirror z hz

/-- **Unavoidability**, assuming the reducibility argument as `hqt`: if no dart of a minimal
counterexample fits the quiz tree of the configurations, there is no minimal counterexample. -/
theorem not_minimalCounterExample_of_no_qztFit
    (hqt : ∀ G : Hypermap, G.MinimalCounterExample → ∀ y : G.Dart, ¬ G.QztFit y theQuizTree)
    (G : Hypermap) : ¬ G.MinimalCounterExample := by
  have h := checkHyps_the hqt
  refine not_minimalCounterExample_of_check h (fun n h5 h11 G x hx => ?_)
    checkDbound1_theRedpart G
  interval_cases n
  · exact Present5.arity_ne h G x hx
  · exact Present6.arity_ne h G x hx
  · exact Present7.arity_ne h G x hx
  · exact Present8.arity_ne h G x hx
  · exact Present9.arity_ne h G x hx
  · exact Present10.arity_ne h G x hx
  · exact Present11.arity_ne h G x hx

/-- **Unavoidability** (Gonthier's `unavoidability`), given the soundness of the configuration
quizzes (`hemb`, `hval`, Gonthier's `embeddable_cfquiz` and `valid_cfquiz`): if every
configuration is C-reducible, there is no minimal counterexample. -/
theorem unavoidability_of_cfquiz (h : reducibility)
    (hemb : ∀ cf : Config, isQuizR (cfquiz cf) = true → (cfmap cf).map.Embeddable (cfring cf))
    (hval : ∀ cf : Config, isQuizR (cfquiz cf) = true →
      ∃ u, ValidQuiz (cfring cf) u (cfquiz cf))
    (G : Hypermap) : ¬ G.MinimalCounterExample :=
  not_minimalCounterExample_of_no_qztFit (no_qztFit_of_reducibility h hemb hval) G

/-- **Unavoidability** (Gonthier's `unavoidability`): if every configuration is C-reducible,
there is no minimal counterexample. -/
theorem unavoidability (h : reducibility) (G : Hypermap) : ¬ G.MinimalCounterExample :=
  unavoidability_of_cfquiz h (fun _ hq => embeddable_cfquiz hq) (fun _ hq => valid_cfquiz hq) G

end MetaMathlibExt.FourColor
