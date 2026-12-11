/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.TreeTraceReconstructionIndels

/-! # Checks on the sequence channel and the labelling of its leaves -/

@[expose] public section

open Phylogenetics.TreeTrace MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal

-- Even certain insertion cannot create a site without an old site on its left.
example (s δ : I) : edgeLaw s δ 1 [] = PMF.pure [] := rfl

-- The empty trace needs *both* deletion and absence of insertion at each old site.
example (s δ ι : I) : edgeLaw s δ ι [true, false, true] [] =
    ((unitInterval.toNNReal δ : ℝ≥0∞) * unitInterval.toNNReal (unitInterval.symm ι)) ^ 3 :=
  edgeLaw_empty_mass s δ ι _

-- Simultaneous certain deletion and insertion produces a new bit even when the old one dies.
example (s : I) : edgeLaw s 1 1 [true] [] = 0 := by simp [edgeLaw_empty_mass]

-- The two orientations of a fixed word give the same channel after interchanging flip rates.
example (s δ ι : I) : edgeLaw (unitInterval.symm s) δ ι [false, true, false] =
    edgeLaw s δ ι [true, false, true] := edgeLaw_complement s δ ι [true, false, true]

-- With certain substitution and no indel the old bits flip in place, without reordering.
example : edgeLaw 1 0 0 [true, true, false] = PMF.pure [false, false, true] := by
  simp [edgeLaw, PMF.toPMF_dirac, PMF.pure_map]

-- Insertion is to the right: the first bit remains the parent's bit; the second one is fair.
example : edgeLaw 0 0 1 [true] =
    (PMF.uniformFintype Bool).map (fun b => [true, b]) := by
  simp [edgeLaw, PMF.toPMF_dirac, PMF.pure_map, PMF.map_bind, PMF.map, Function.comp_def]

-- A positive-length sequence cannot meet the literal strict site bound at β = 0, even after
-- restricting the experiment to a good event and renormalizing it.
example {Ω : Type*} [MeasurableSpace Ω] (G : Measure Ω) [IsFiniteMeasure G] {k : ℕ} (hk : 0 < k)
    (root : Ω → Fin k → Bool) (guess : Ω → List Bool) :
    ¬ ∀ j : Fin k, (1 - (0 : ℝ)) * G.real Set.univ <
      G.real {w | (guess w)[j.val]? = some (root w j)} := by
  intro h
  have hj := h ⟨0, hk⟩
  simp only [sub_zero, one_mul] at hj
  exact (not_lt_of_ge (measureReal_mono (Set.subset_univ _))) hj

-- With height zero the only leaf is the given root, not a fresh draw.
example (s δ ι : I) : leafLaw s δ ι 3 0 [false, true] = PMF.pure (fun _ => [false, true]) := rfl

-- The two different root sites have a uniform joint law even after sampling all nine leaves.
example (s δ ι : I) : (rootLeafLaw s δ ι 3 2 2).map Prod.fst =
    PMF.uniformFintype (Fin 2 → Bool) := rootLeafLaw_root _ _ _ _ _ _
