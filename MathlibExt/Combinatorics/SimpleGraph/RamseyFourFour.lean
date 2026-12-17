/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`SqueezeBench/Problems/Ramsey/README.md` (leansolving/SqueezeBench):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: P. Manrique, H. Xia, S. Szeider.
The theorem statement restates the value R(4,4) = 18 in the “Known values” table at
commit e2e19eef093a77882da57f348def029533ec2d5e for the repository's graph Ramsey number.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
import MathlibExt.Combinatorics.SimpleGraph.SmallRamseyBounds

/-!
# The Ramsey number R(4, 4)

Every graph on eighteen vertices contains a clique of size four or an
independent set of size four, and the Paley graph on seventeen vertices
contains neither. Together these give `graphRamsey_four_four`.
-/

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted

open _root_.SimpleGraph
open MathlibExt.Combinatorics.RamseyErdosLowerBound (classicalRamsey_mono exists_classicalRamsey)
open MathlibExt.Combinatorics.SimpleGraph.SmallRamseyBounds (card_lt_nine cliqueFree_of_sublists)

namespace FourFour

/-- The Ramsey property for `(4, 4)` holds at `18`: a vertex of a graph on
eighteen vertices has at least nine neighbors or at least nine non-neighbors,
and either set carries a `K_3` extending to a `K_4`, or a `K_4` in the
complement, by the bound for `(3, 4)` above. -/
private lemma ramsey_at_eighteen : classicalRamsey 4 4 18 := by
  classical
  intro G
  rw [← not_cliqueFree_iff_top_isContained, ← not_cliqueFree_iff_top_isContained]
  by_contra! h
  obtain ⟨hG, hI⟩ := h
  set S := G.neighborSet (0 : Fin 18) with hS
  set T := Gᶜ.neighborSet (0 : Fin 18) with hT
  have hcompl_induce : ∀ (H : SimpleGraph (Fin 18)) (U : Set (Fin 18)),
      (H.induce U)ᶜ = Hᶜ.induce U := by
    intro H U
    ext a b
    simp [compl_adj, Subtype.ext_iff]
  have hS3 : (G.induce S).CliqueFree 3 := by
    rw [cliqueFree_induce_iff]
    have h4 : G.CliqueFreeOn Set.univ 4 := hG.cliqueFreeOn
    have h3 := CliqueFreeOn.of_succ G h4 (Set.mem_univ (0 : Fin 18))
    simpa [hS] using h3
  have hS4 : (G.induce S)ᶜ.CliqueFree 4 := by
    rw [hcompl_induce, cliqueFree_induce_iff]
    exact hI.cliqueFreeOn
  have hcardS : Fintype.card S < 9 := card_lt_nine hS3 hS4
  have hT3 : ((G.induce T)ᶜ).CliqueFree 3 := by
    rw [hcompl_induce, cliqueFree_induce_iff]
    have h4 : Gᶜ.CliqueFreeOn Set.univ 4 := hI.cliqueFreeOn
    have h3 := CliqueFreeOn.of_succ Gᶜ h4 (Set.mem_univ (0 : Fin 18))
    simpa [hT] using h3
  have hT4 : ((G.induce T)ᶜ)ᶜ.CliqueFree 4 := by
    rw [compl_compl, cliqueFree_induce_iff]
    exact hG.cliqueFreeOn
  have hcardT : Fintype.card T < 9 := card_lt_nine hT3 hT4
  rw [card_neighborSet_eq_degree] at hcardS
  have hcardT' : Fintype.card ↥(Gᶜ.neighborSet (0 : Fin 18)) < 9 := hcardT
  rw [card_neighborSet_eq_degree, degree_compl, Fintype.card_fin] at hcardT'
  omega

/-- The Paley graph on seventeen vertices has no `K_4` and no independent
`4`-set, so the Ramsey property for `(4, 4)` fails at `17`. The kernel checks
every `4`-set, for the graph and for its complement (`decide +kernel`). -/
private lemma not_ramsey_at_seventeen : ¬ classicalRamsey 4 4 17 := by
  let G := circulantGraph ({1, 2, 4, 8, 9, 13, 15, 16} : Set (Fin 17))
  have ht : G.CliqueFree 4 := cliqueFree_of_sublists G (by decide +kernel)
  have hi : Gᶜ.CliqueFree 4 := cliqueFree_of_sublists Gᶜ (by decide +kernel)
  intro h
  exact (h G).elim (fun hc => hc.not_cliqueFree ht) (fun hc => hc.not_cliqueFree hi)

end FourFour

/-- **The value of $R(4, 4)$.** The classical Ramsey number $R(4, 4)$ equals $18$.

Source: R. E. Greenwood and A. M. Gleason, *Combinatorial relations and
chromatic graphs*, Canad. J. Math. 7 (1955), 1–7; S. P. Radziszowski, *Small
Ramsey Numbers*, Electron. J. Combin. Dynamic Survey DS1;
listed in leansolving/SqueezeBench `SqueezeBench/Problems/Ramsey/README.md`. -/
public theorem graphRamsey_four_four : graphRamsey 4 4 = 18 := by
  rw [graphRamsey_eq_sInf]
  apply le_antisymm (Nat.sInf_le FourFour.ramsey_at_eighteen)
  refine le_csInf ⟨18, FourFour.ramsey_at_eighteen⟩ fun n hn => ?_
  by_contra! h
  exact FourFour.not_ramsey_at_seventeen (classicalRamsey_mono (by omega : n ≤ 17) hn)

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted
