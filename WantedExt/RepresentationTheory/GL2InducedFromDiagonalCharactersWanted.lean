/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.AutomorphicForm.InducedSection
public import Mathlib.RepresentationTheory.Induced

@[expose] public section

namespace WantedExt.RepresentationTheory.GL2InducedFromDiagonalCharactersWanted

def borelDiagChar {F : Type} [CommRing F] (α β : Fˣ →* ℂˣ) :
    ↥(AutomorphicForm.borelSubgroup F) →* ℂˣ :=
  α.comp AutomorphicForm.borelDiagFst * β.comp AutomorphicForm.borelDiagSnd

noncomputable def diagCharRep {F : Type} [CommRing F] (α β : Fˣ →* ℂˣ) :
    Rep ℂ ↥(AutomorphicForm.borelSubgroup F) :=
  Rep.of ((Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp
    ((Units.coeHom ℂ).comp (borelDiagChar α β)))

/-- **The representation of finite `GL₂` induced from two diagonal characters.**
Let `F` be a finite field of odd order, `G = GL₂(F)` with upper-triangular Borel
subgroup `B`, and `α β : Fˣ →* ℂˣ`. Then `V_{α,β} = Ind_B^G ℂ_λ`, where
`λ $\begin{pmatrix} a & b \\ 0 & d \end{pmatrix} = α(a) * β(d)` and `ℂ_λ` is the
line on which `B` acts by `λ`. Here `Ind` is `Rep.ind` along
`AutomorphicForm.borelSubgroup`; since `B` has finite index in `G`, this agrees
with coinduction by `Rep.indCoindIso`.
Sources: P. Etingof et al., _Introduction to representation theory_, §5.25.3, before
Theorem 5.25.2, pp. 138–139; A. Prasad, _Representations of GL₂(F_q) and SL₂(F_q),
and some remarks about GLₙ(F_q)_, arXiv:0712.4051, §2.3, (2.2), p. 8, and the
definition preceding Proposition 2.6, p. 9. -/
public def_wanted gl2InducedFromDiagonalCharacters (F : Type) [Field F] [Fintype F]
    (hF : Odd (Fintype.card F)) (α β : Fˣ →* ℂˣ) :
    { V : Rep ℂ (GL (Fin 2) F) //
      V = Rep.ind (AutomorphicForm.borelSubgroup F).subtype (diagCharRep α β) }

end WantedExt.RepresentationTheory.GL2InducedFromDiagonalCharactersWanted
