/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section

namespace MathlibExt.Geometry.MetricSpaceClosedEmbeddingWanted

universe u

/-- Every metric space admits an isometric embedding with closed image in a real normed
vector space. The source may be empty or incomplete; the target is not required to be
complete, and the image is not required to be a linear subspace.

Sources: R. Arens and J. Eells, Jr., *On embedding uniform and topological spaces*,
Pacific Journal of Mathematics 6 (1956), 397–403, opening theorem on p. 397 and §3,
pp. 400–401, https://msp.org/pjm/1956/6-3/pjm-v6-n3-p01-s.pdf;
F. Paulin, *Topologie, analyse et calcul différentiel*, ENS preliminary edition,
2008–09, §1.3, E.5, p. 17,
https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf. -/
public theorem_wanted exists_isometry_closed_range (X : Type u) [MetricSpace X] :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (f : X → V),
      Isometry f ∧ IsClosed (Set.range f)

end MathlibExt.Geometry.MetricSpaceClosedEmbeddingWanted
