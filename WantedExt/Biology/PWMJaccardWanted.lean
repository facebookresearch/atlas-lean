/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Motifs.PWMJaccard

/-! # Jaccard metric on thresholded position weight matrices -/

@[expose] public section

namespace WantedExt.Biology.PWMJaccardWanted

open Cslib.Bioinformatics.Motifs.PWM.Alignment

/-- The Jaccard distance optimized over all integer shifts and both orientations is a
pseudometric on PWM-threshold pairs under an i.i.d. background with positive letter
probabilities and equal probabilities for A/T and C/G. It induces a metric on binding-site
models identified by equality of their accepted word sets after zero-column padding and
optional reverse complementation. The quotient distance equals the optimized distance.

`Background` supplies the background assumptions, and `Model.inhabited` requires a nonempty
accepted word set, ensuring positive P-values and Jaccard denominators. Each model keeps its
own threshold; the result applies in particular to every subfamily at fixed P-value levels.
`distance` optimizes the fixed-alignment distance over all shifts and both strands; its
maximum-similarity formulation is `distance_eq_one_sub_max`. Finite-word probabilities reuse
`PWM.bgLik`, agreeing with `PWM.pValue` for integral scores by `wordMass_int_tail`.

Source: I. E. Vorontsov, I. V. Kulakovskiy and V. J. Makeev, "Jaccard index based similarity
measure to compare transcription factor binding site models", Algorithms for Molecular Biology
8 (2013), 23, Algorithm section, Lemmas 1–3 and the Theorem in the Appendix,
https://doi.org/10.1186/1748-7188-8-23. The alignment range includes all integer shifts so that
composed alignments are allowed, and the background is strand-symmetric. -/
public theorem_wanted bindingModels_metric (B : Background) :
    ((∀ M : Model, distance B M M = 0) ∧
      (∀ M N : Model, distance B M N = distance B N M) ∧
      ∀ M N O : Model, distance B M O ≤ distance B M N + distance B N O) ∧
    (∀ M N : Models B,
      dist (SeparationQuotient.mk M : BindingModels B) (SeparationQuotient.mk N) =
        distance B M N) ∧
    (∀ x y : BindingModels B, dist x y = 0 → x = y) ∧
    ∀ M N : Models B,
      (SeparationQuotient.mk M : BindingModels B) = SeparationQuotient.mk N ↔
        ∃ (flip : Bool) (l r l' r' : ℕ),
          (M.pad l r).SameWords ((if flip then N.reverseComplement else N).pad l' r')

end WantedExt.Biology.PWMJaccardWanted
