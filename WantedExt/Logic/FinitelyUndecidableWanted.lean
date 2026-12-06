/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.ModelTheory.Encoding
public import Mathlib.ModelTheory.Satisfiability

@[expose] public section

namespace MathlibExt.Logic.FinitelyUndecidableWanted

open FirstOrder

universe u v w

/-- A numbering of all function and relation symbols, with arities included. -/
structure FiniteAlphabet (L : Language.{u, v}) where
  size : ℕ
  index : L.Symbols ≃ Fin size

@[instance_reducible] def functionEncoding (L : Language.{u, v})
    (A : FiniteAlphabet L) : Encodable (Σ n, L.Functions n) :=
  Encodable.ofLeftInjection (fun f => A.index (.inl f))
    (fun i => (A.index.symm i).getLeft?) (fun f => by simp)

@[instance_reducible] def relationEncoding (L : Language.{u, v})
    (A : FiniteAlphabet L) : Encodable (Σ n, L.Relations n) :=
  Encodable.ofLeftInjection (fun r => A.index (.inr r))
    (fun i => (A.index.symm i).getRight?) (fun r => by simp)

@[instance_reducible] def formulaEncoding (L : Language.{u, v})
    (A : FiniteAlphabet L) : Encodable (Σ n, L.BoundedFormula Empty n) :=
  letI := functionEncoding L A
  letI := relationEncoding L A
  Encodable.ofLeftInjection (fun φ => φ.2.listEncode)
    (fun l => (Language.BoundedFormula.listDecode l)[0]?) (fun φ => by
      rw [← List.flatMap_singleton (fun ψ : Σ n, L.BoundedFormula Empty n => ψ.2.listEncode) φ,
        Language.BoundedFormula.listDecode_encode_list]
      rfl)

@[instance_reducible] def sentenceEncoding (L : Language.{u, v})
    (A : FiniteAlphabet L) : Encodable L.Sentence :=
  letI := formulaEncoding L A
  Encodable.ofLeftInjection (fun φ => (⟨0, φ⟩ : Σ n, L.BoundedFormula Empty n))
    (fun s => match s with | ⟨0, φ⟩ => some φ | ⟨_ + 1, _⟩ => none) (fun _ => rfl)

/-- Mathlib's prefix syntax encoding, using only the supplied finite symbol numbering. -/
def sentenceCode (L : Language.{u, v}) (A : FiniteAlphabet L) (φ : L.Sentence) : ℕ :=
  @Encodable.encode _ (sentenceEncoding L A) φ

/-- Semantic consequences in the original language. -/
def consequences (L : Language.{u, v}) (T : L.Theory) : L.Theory := {φ | T ⊨ᵇ φ}

/-- A finite presentation with exactly the same semantic consequences. -/
def IsFinitelyAxiomatizable (L : Language.{u, v}) (T : L.Theory) : Prop :=
  ∃ F : Finset L.Sentence, consequences L (F : L.Theory) = consequences L T

/-- A total multi-stack decision procedure, specified on every sentence code. -/
def DecidableConsequences (L : Language.{u, v}) (A : FiniteAlphabet L) (T : L.Theory) : Prop :=
  ∃ accepts : ℕ → Prop, Cslib.Decidability.TM2Decidable accepts ∧
    ∀ φ : L.Sentence, accepts (sentenceCode L A φ) ↔ φ ∈ consequences L T

/-- Finite undecidability for theories and for their structures, with defining specifications. -/
structure FiniteUndecidability (L : Language.{u, v}) (A : FiniteAlphabet L) where
  onTheory : L.Theory → Prop
  onStructure : (M : Type w) → [L.Structure M] → [Nonempty M] → Prop
  theory_iff : ∀ T : L.Theory, onTheory T ↔
    ∀ S : L.Theory, S ⊆ T → IsFinitelyAxiomatizable L S → ¬ DecidableConsequences L A S
  structure_iff : ∀ (M : Type w) [L.Structure M] [Nonempty M],
    onStructure M ↔ onTheory (L.completeTheory M)

/-- A theory in a finite first-order language is finitely undecidable when every finitely
axiomatizable subtheory in the same language has undecidable semantic consequences. This includes
the empty subtheory. A structure is finitely undecidable when its complete theory is. The syntax
coding is fixed by the finite symbol numbering; no encoding of sentences is chosen separately.

Sources: B. Tyrrell, *Finite undecidability in NIP fields*, Definition 1.3,
arXiv:2210.12729v4, doi:10.1017/jsl.2023.73; and *Finite undecidability in PAC and PRC fields*,
Section 1, arXiv:2212.12918v2, doi:10.1016/j.apal.2024.103465. -/
def_wanted finitelyUndecidable (L : Language.{u, v}) (A : FiniteAlphabet L) :
  FiniteUndecidability.{u, v, w} L A

end MathlibExt.Logic.FinitelyUndecidableWanted
