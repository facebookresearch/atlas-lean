/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Frame consequence for ALC concepts
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.ALC
public import CSLibExt.Logics.Modal.Kripke
public import CSLibExt.Logics.Modal.Bisimulation
public import CSLibExt.Logics.Modal.StandardTranslation
public import Mathlib.Basic.Finite.Defs

@[expose] public section

namespace Cslib.Logic.AlcFrameConsequenceWanted

universe u v d

/-- An `R`-frame for ALC concepts over a finite set `R` of role names (represented as a finite
type): a nonempty domain `Domain` with a binary relation `rel r` for each role `r : R`.
`ALC^R` consists of the `Cslib.Logic.Modal.ALC.Concept`s over `R`; every such concept
automatically has its role names in `R`. -/
structure AlcFrame (R : Type v) [Finite R] (Domain : Type d) where
  /-- Every frame has a nonempty domain. -/
  nonempty_domain : Nonempty Domain
  /-- The binary relation for each role name. -/
  rel : R → Domain → Domain → Prop

/-- An ALC interpretation is based on an `R`-frame when it has exactly that domain (via
`hDomain`) and those role relations (via `hRel`, pointwise for each role and pair).
Concept interpretations may vary; individual names are fixed to `Empty` following
`IsSubsumedBy`, since concepts do not mention individuals. -/
structure IsBasedOn {ConceptName : Type u} {R : Type v} [Finite R] {Domain : Type d}
    (F : AlcFrame R Domain)
    (I : Cslib.Logic.Modal.ALC.Interpretation ConceptName R Empty) : Prop where
  /-- The interpretation has exactly the frame's domain. -/
  hDomain : I.Domain = Domain
  /-- The interpretation has exactly the frame's role relations. -/
  hRel : ∀ (r : R) (x y : I.Domain),
    I.modal.toFrame.diagonal r x y ↔ F.rel r (cast hDomain x) (cast hDomain y)

/-- The frame-validity notions for ALC concepts over a finite set `R` of role names: frame
validity, pointed-frame validity, and frame consequence. `frameConsequence` provides this
package together with the defining equivalence of each notion. -/
structure FrameConsequenceData (ConceptName : Type u) (R : Type v) [Finite R] where
  /-- Frame validity: for `C ∈ ALC^R`, `F ⊨ C` holds when `C` holds at every element in every
  interpretation based on `F` (that is, `C^I` is the whole domain for every based `I`). -/
  frameValid : ∀ {Domain : Type d},
    AlcFrame R Domain → Cslib.Logic.Modal.ALC.Concept ConceptName R → Prop
  /-- Pointed-frame validity: in a pointed frame `(F, d)` with `d : Domain`, `(F, d) ⊨ C` holds
  when `d` satisfies `C` in every interpretation based on `F` (transported along the domain
  equality). -/
  pointedFrameValid : ∀ {Domain : Type d},
    AlcFrame R Domain → Domain → Cslib.Logic.Modal.ALC.Concept ConceptName R → Prop
  /-- Frame consequence: for `C, D ∈ ALC^R`, `C ⊨_fr D` holds when every `R`-frame validating `C`
  also validates `D`, where each validity independently quantifies over interpretations of
  concept names. This is not the per-interpretation implication `C^I ⊆ D^I`. -/
  consequence : Cslib.Logic.Modal.ALC.Concept ConceptName R →
    Cslib.Logic.Modal.ALC.Concept ConceptName R → Prop

/-- For `C, D ∈ ALC^R`, frame consequence `C ⊨_fr D` holds when every `R`-frame validating `C`
also validates `D`: `∀ F, F ⊨ C → F ⊨ D`, where each validity independently quantifies over
interpretations of concept names. This is not the per-interpretation implication `C^I ⊆ D^I`.
Frame validity `F ⊨ C` means `C^I` is the whole domain in every interpretation `I` based on
`F`. In a pointed frame `(F, d)` with `d : Domain`, `(F, d) ⊨ C` means `d` satisfies `C` in
every interpretation based on `F` (transported along the domain equality).
Use `(❰frameConsequence❱).val` as the package; `.property.1`, `.property.2.1` and
`.property.2.2` give the defining equivalences of frame validity, pointed-frame validity and
frame consequence respectively.
Source: P. A. Bonatti, C. Lutz and F. Wolter, The Complexity of Circumscription in
Description Logic, Journal of Artificial Intelligence Research 35 (2009), 717-773,
doi:10.1613/jair.2763, §5, p. 746 (frame, frame validity, semantic consequence and
restriction to `R`), and Appendix C, p. 767 (pointed validity),
https://jair.org/index.php/jair/article/download/10620/25399. -/
public def_wanted frameConsequence {ConceptName : Type u} {R : Type v} [Finite R] :
    {Data : FrameConsequenceData ConceptName R //
      (∀ (Domain : Type d) (F : AlcFrame R Domain)
        (C : Cslib.Logic.Modal.ALC.Concept ConceptName R),
        Data.frameValid F C ↔
          ∀ (I : Cslib.Logic.Modal.ALC.Interpretation ConceptName R Empty),
            IsBasedOn F I → ∀ (x : I.Domain),
            Cslib.Logic.Modal.Satisfies I.modal x C)
      ∧ (∀ (Domain : Type d) (F : AlcFrame R Domain) (d : Domain)
        (C : Cslib.Logic.Modal.ALC.Concept ConceptName R),
        Data.pointedFrameValid F d C ↔
          ∀ (I : Cslib.Logic.Modal.ALC.Interpretation ConceptName R Empty)
            (hb : IsBasedOn F I),
            Cslib.Logic.Modal.Satisfies I.modal (cast hb.hDomain.symm d) C)
      ∧ (∀ (C D : Cslib.Logic.Modal.ALC.Concept ConceptName R),
        Data.consequence C D ↔
          ∀ (Domain : Type d) (F : AlcFrame R Domain),
            Data.frameValid F C → Data.frameValid F D)}

end Cslib.Logic.AlcFrameConsequenceWanted
