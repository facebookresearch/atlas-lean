/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.ALC

@[expose] public section

namespace Cslib.Logic.Modal.ALCTBoxGlobalConceptWanted

universe u v w d

/-- The global concept `Ĉ_T = ⋀ (¬C_i ⊔ D_i)` for a TBox `T`: the finite conjunction over
`T.map (¬lhs ⊔ rhs)`, with empty conjunction `⊤`. -/
def globalConcept {ConceptName : Type u} {Role : Type v}
    (T : ALC.TBox ConceptName Role) : ALC.Concept ConceptName Role :=
  Cslib.Logic.finiteAnd (T.map (fun g => g.lhs.not.or g.rhs))

/-- **A single global concept for an ALC TBox.** For a finite TBox `T = {C_i ⊑ D_i}`, let
`Ĉ_T = ⋀_i (¬C_i ⊔ D_i)` with empty conjunction `⊤`. An interpretation `I` models `T` if and
only if `Ĉ_T` holds at every domain element, i.e. its extension is the whole domain; hence the
single terminological axiom `Ĉ_T ≐ ⊤`, as the pair of inclusions `Ĉ_T ⊑ ⊤` and `⊤ ⊑ Ĉ_T`,
has the same models as `T`. Finiteness is the list form of `TBox`.

Sources: F. Baader and U. Sattler, “An overview of tableau algorithms for description
logics”, _Studia Logica_ 69(1):5–40, 2001,
[PDF](https://lat.inf.tu-dresden.de/research/papers/2001/BaaderSattler-StudiaLogica.pdf),
§5, Definition 4 (p. 15), and §5.2, reduction to one axiom (pp. 17–18);
M. Krötzsch, F. Simančík and I. Horrocks, “A Description Logic Primer”,
[arXiv:1201.4089v1](https://arxiv.org/abs/1201.4089v1), §4, Table 2 (p. 11). -/
theorem_wanted modelsTBox_iff_globalConcept {ConceptName : Type u} {Role : Type v}
    {Individual : Type w} (I : ALC.Interpretation.{u, v, w, d} ConceptName Role Individual)
    (T : ALC.TBox ConceptName Role) :
  (I.ModelsTBox T ↔ ∀ x, Satisfies I.modal x (globalConcept T)) ∧
  (I.ModelsTBox T ↔ I.ModelsTBox [{lhs := globalConcept T, rhs := ⊤},
    {lhs := ⊤, rhs := globalConcept T}])

end Cslib.Logic.Modal.ALCTBoxGlobalConceptWanted
