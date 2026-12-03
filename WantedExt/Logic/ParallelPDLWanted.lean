/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.Kripke
public import CSLibExt.Logics.PDL.ParallelPDL

@[expose] public section

namespace Cslib.PDL.Parallel

universe u v w

/-- PRSPDL has mutually defined formulas (atoms, falsity, implication and boxes) and programs
(atomic actions, two recovery operations, two storage operations, tests, sequencing, parallel
composition and iteration), with no choice constructor. Its separated models have nonempty
state carriers, arbitrary atomic relations and valuations, and an unconstrained, ordered,
set-valued composition operation. Each interpreted program gives a Kripke model on the same
states. Parallel execution decomposes the source, runs the two component programs, and
recomposes their results into the target. Recovery extracts a component of the source;
storage makes the source a component of the target. Tests, sequencing, iteration and truth
have the ordinary PDL semantics. Satisfiability means truth somewhere in some separated model;
validity means truth everywhere in every such model. The variable-free fragment excludes
propositional atoms throughout formulas and program tests, while allowing atomic programs.

The syntax and models are those of `Cslib.PDL.Parallel`; their interpretation reuses
`Cslib.PDL.Formula`, `Cslib.PDL.Program` and `Cslib.PDL.Model`. Following the existing
`Satisfiable` and `Valid` definitions, their state carriers lie in `Type (max u v)`;
the local semantic clauses hold for carriers in any universe `w`.

Source: M. Rybakov and D. Shkatov, "Complexity and expressivity of propositional dynamic logics
with finitely many variables", Logic Journal of the IGPL 26(5):539–547 (2018),
doi:10.1093/jigpal/jzy014, Section 2; arXiv:1901.06407v1,
https://arxiv.org/abs/1901.06407v1. -/
public theorem_wanted prspdl_specification (Atom : Type u) (Label : Type v) :
    (∀ (W : Type w) (M : Model W Atom Label),
      Nonempty W ∧
      (∀ (α : Program Atom Label), ∃ K : Cslib.Modal.KripkeModel W Atom,
        K.rel = ProgRel M α ∧ K.valuation = M.base.valuation) ∧
      (∀ (α : Program Atom Label) (s t : W),
        ProgRel M α s t ↔ PDL.ProgRel M.toRelModel (α.toPDL M) s t) ∧
      (∀ (φ : Formula Atom Label) (s : W),
        Sat M φ s ↔ PDL.Sat M.toRelModel (φ.toPDL M) s) ∧
      (∀ (a : Label) (s t : W), ProgRel M (.atomic a) s t ↔ M.base.rel a s t) ∧
      (∀ (φ : Formula Atom Label) (s t : W),
        ProgRel M (.test φ) s t ↔ s = t ∧ Sat M φ s) ∧
      (∀ (α β : Program Atom Label) (s t : W),
        ProgRel M (.seq α β) s t ↔ ∃ z, ProgRel M α s z ∧ ProgRel M β z t) ∧
      (∀ (α : Program Atom Label) (s t : W),
        ProgRel M (.star α) s t ↔ Relation.ReflTransGen (ProgRel M α) s t) ∧
      (∀ (α β : Program Atom Label) (s t : W),
        ProgRel M (.parallel α β) s t ↔ ∃ x₁ x₂ y₁ y₂,
          s ∈ M.compose x₁ x₂ ∧ t ∈ M.compose y₁ y₂ ∧
            ProgRel M α x₁ y₁ ∧ ProgRel M β x₂ y₂) ∧
      (∀ (s t : W), ProgRel M .recoverLeft s t ↔ ∃ z, s ∈ M.compose t z) ∧
      (∀ (s t : W), ProgRel M .recoverRight s t ↔ ∃ z, s ∈ M.compose z t) ∧
      (∀ (s t : W), ProgRel M .storeLeft s t ↔ ∃ z, t ∈ M.compose s z) ∧
      (∀ (s t : W), ProgRel M .storeRight s t ↔ ∃ z, t ∈ M.compose z s) ∧
      (∀ (p : Atom) (s : W), Sat M (.atom p) s ↔ M.base.valuation s p) ∧
      (∀ (s : W), ¬ Sat M .bot s) ∧
      (∀ (φ ψ : Formula Atom Label) (s : W),
        Sat M (.imp φ ψ) s ↔ (Sat M φ s → Sat M ψ s)) ∧
      (∀ (α : Program Atom Label) (φ : Formula Atom Label) (s : W),
        Sat M (.box α φ) s ↔ ∀ t, ProgRel M α s t → Sat M φ t)) ∧
    (∀ (φ : Formula Atom Label), Satisfiable φ ↔
      ∃ (W : Type (max u v)) (M : Model W Atom Label) (s : W), Sat M φ s) ∧
    (∀ (φ : Formula Atom Label), Valid φ ↔
      ∀ (W : Type (max u v)) (M : Model W Atom Label) (s : W), Sat M φ s) ∧
    (∀ (p : Atom), ¬ (Formula.atom (Label := Label) p).VariableFree) ∧
    (Formula.bot (Atom := Atom) (Label := Label)).VariableFree ∧
    (∀ (φ ψ : Formula Atom Label),
      (Formula.imp φ ψ).VariableFree ↔ φ.VariableFree ∧ ψ.VariableFree) ∧
    (∀ (α : Program Atom Label) (φ : Formula Atom Label),
      (Formula.box α φ).VariableFree ↔ α.VariableFree ∧ φ.VariableFree) ∧
    (∀ (a : Label), (Program.atomic (Atom := Atom) a).VariableFree) ∧
    (Program.recoverLeft (Atom := Atom) (Label := Label)).VariableFree ∧
    (Program.recoverRight (Atom := Atom) (Label := Label)).VariableFree ∧
    (Program.storeLeft (Atom := Atom) (Label := Label)).VariableFree ∧
    (Program.storeRight (Atom := Atom) (Label := Label)).VariableFree ∧
    (∀ (φ : Formula Atom Label), (Program.test φ).VariableFree ↔ φ.VariableFree) ∧
    (∀ (α β : Program Atom Label),
      (Program.seq α β).VariableFree ↔ α.VariableFree ∧ β.VariableFree) ∧
    (∀ (α β : Program Atom Label),
      (Program.parallel α β).VariableFree ↔ α.VariableFree ∧ β.VariableFree) ∧
    (∀ (α : Program Atom Label), (Program.star α).VariableFree ↔ α.VariableFree)

end Cslib.PDL.Parallel
