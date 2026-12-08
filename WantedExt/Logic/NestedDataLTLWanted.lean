/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.NestedDataLTL

@[expose] public section

namespace Cslib.Logic.NestedDataLTLWanted

open Cslib.LTL.NestedData

universe u v d

/-- An interpretation of the two mutually recursive ND-LTL grammars, including tuple
matching, class positions, both directional fragments, models and satisfiability.
The word and formula types are those of `Cslib.LTL.NestedData`: nonempty finite or infinite
words with letters `Set AP × (Attr → Data)`, and position/class formulas with precisely the
constructors of Decker, Habermehl, Leucker and Thoma, *Ordered Navigation on Multi-attributed
Data Words*, CONCUR 2014, §§2, 3 and 5, https://arxiv.org/abs/1404.6064v1. -/
structure NestedDataSemantics (AP : Type u) (Attr : Type v) (Data : Type d)
    [PartialOrder Attr] where
  /-- Equality of the ascending data vectors on principal downsets. -/
  equivalent : Cslib.LTL.Freeze.PartialValuation Attr Data →
    Cslib.LTL.Freeze.PartialValuation Attr Data → Prop
  /-- Positions at which the stored vector occurs. -/
  inClass : (w : Word AP Attr Data) →
    Cslib.LTL.Freeze.PartialValuation Attr Data → w.Position → Prop
  /-- Position-formula satisfaction at any valid position. -/
  positionSatisfies : (w : Word AP Attr Data) → PositionFormula AP Attr → w.Position → Prop
  /-- Class-formula satisfaction, including starting positions outside the class. -/
  classSatisfies : (w : Word AP Attr Data) → ClassFormula AP Attr → w.Position →
    Cslib.LTL.Freeze.PartialValuation Attr Data → Prop
  /-- Position formulas belonging to a directional class fragment. -/
  positionFragment : ClassDirection → PositionFormula AP Attr → Prop
  /-- Class formulas belonging to a directional class fragment. -/
  classFragment : ClassDirection → ClassFormula AP Attr → Prop
  /-- Satisfaction of a position formula by a word. -/
  models : PositionFormula AP Attr → Word AP Attr Data → Prop
  /-- Existence of a word satisfying a position formula. -/
  satisfiable : PositionFormula AP Attr → Prop
  /-- Matching ignores attribute names but preserves order and every stored value. -/
  equivalent_spec : ∀ r s, equivalent r s ↔
    ∃ e : Set.Iic r.root ≃o Set.Iic s.root, ∀ a, r.values a = s.values (e a)
  /-- A matching vector may occur at the downset of any attribute. -/
  inClass_spec : ∀ (w : Word AP Attr Data) r i,
    inClass w r i ↔ ∃ x : Attr, equivalent r (w.datum i x)
  /-- Boolean and whole-word temporal clauses, and capture before signed shifting. -/
  position_spec : ∀ (w : Word AP Attr Data) (φ : PositionFormula AP Attr) i,
    positionSatisfies w φ i ↔ match φ with
    | .atom p => p ∈ (w.letter i).1
    | .not φ => ¬ positionSatisfies w φ i
    | .and φ ψ => positionSatisfies w φ i ∧ positionSatisfies w ψ i
    | .next φ => ∃ j : w.Position, j.val = i.val + 1 ∧ positionSatisfies w φ j
    | .prev φ => ∃ j : w.Position, j.val + 1 = i.val ∧ positionSatisfies w φ j
    | .until φ ψ => ∃ j, i ≤ j ∧ positionSatisfies w ψ j ∧
        ∀ k, i ≤ k → k < j → positionSatisfies w φ k
    | .since φ ψ => ∃ j, j ≤ i ∧ positionSatisfies w ψ j ∧
        ∀ k, j < k → k ≤ i → positionSatisfies w φ k
    | .bindClass x offset ψ => ∃ j : w.Position,
        (j.val : ℤ) = (i.val : ℤ) + offset ∧ classSatisfies w ψ j (w.datum i x)
  /-- Class navigation uses the nearest matching position and class-restricted intervals. -/
  class_spec : ∀ (w : Word AP Attr Data) (ψ : ClassFormula AP Attr) i r,
    classSatisfies w ψ i r ↔ match ψ with
    | .check x => equivalent (w.datum i x) r
    | .not ψ => ¬ classSatisfies w ψ i r
    | .and ψ χ => classSatisfies w ψ i r ∧ classSatisfies w χ i r
    | .next ψ => ∃ j, IsLeast {k | i < k ∧ inClass w r k} j ∧ classSatisfies w ψ j r
    | .prev ψ => ∃ j, IsGreatest {k | k < i ∧ inClass w r k} j ∧ classSatisfies w ψ j r
    | .until ψ χ => ∃ j, i ≤ j ∧ inClass w r j ∧ classSatisfies w χ j r ∧
        ∀ k, i ≤ k → k < j → inClass w r k → classSatisfies w ψ k r
    | .since ψ χ => ∃ j, j ≤ i ∧ inClass w r j ∧ classSatisfies w χ j r ∧
        ∀ k, j < k → k ≤ i → inClass w r k → classSatisfies w ψ k r
    | .position φ => positionSatisfies w φ i
  /-- Both fragments retain all whole-word temporal operators. -/
  positionFragment_spec : ∀ dir (φ : PositionFormula AP Attr),
    positionFragment dir φ ↔ match φ with
    | .atom _ => True
    | .not φ | .next φ | .prev φ => positionFragment dir φ
    | .and φ ψ | .until φ ψ | .since φ ψ => positionFragment dir φ ∧ positionFragment dir ψ
    | .bindClass _ _ ψ => classFragment dir ψ
  /-- ND-LTL⁺ permits only future class operators; ND-LTL⁻ permits only past ones. -/
  classFragment_spec : ∀ dir (ψ : ClassFormula AP Attr),
    classFragment dir ψ ↔ match ψ with
    | .check _ => True
    | .not ψ => classFragment dir ψ
    | .and ψ χ => classFragment dir ψ ∧ classFragment dir χ
    | .next ψ => dir = .future ∧ classFragment dir ψ
    | .prev ψ => dir = .past ∧ classFragment dir ψ
    | .until ψ χ => dir = .future ∧ classFragment dir ψ ∧ classFragment dir χ
    | .since ψ χ => dir = .past ∧ classFragment dir ψ ∧ classFragment dir χ
    | .position φ => positionFragment dir φ
  /-- A word is a model exactly when its first position satisfies the formula. -/
  models_spec : ∀ φ (w : Word AP Attr Data), models φ w ↔ positionSatisfies w φ w.first
  /-- Satisfiability ranges over both nonempty finite and infinite words. -/
  satisfiable_spec : ∀ φ, satisfiable φ ↔ ∃ w : Word AP Attr Data, models φ w
  /-- Ordinary future LTL uses the existing LTL syntax and ω-word semantics. -/
  ltl_agrees : ∀ (q : AP) (w : Cslib.ωSequence (Letter AP Attr Data))
    (φ : Cslib.LTL.Formula AP) (i : ℕ),
    positionSatisfies (.infinite w) (PositionFormula.ofLTL q φ) ⟨i, trivial⟩ ↔
      Cslib.LTL.Word.SatisfiesAt (fun a b => b ∈ a.1) w i φ

/-- **Nested data LTL.** Construct the semantics, tuple matching, class positions, recursive
ND-LTL⁺/ND-LTL⁻ fragments, models and satisfiability for finite propositions and attributes,
an infinite data domain and a partially ordered attribute forest (every principal downset
is a chain). Use the existing mutually recursive position/class grammars and nonempty finite
or infinite multi-attributed words. Class binding stores the original downset valuation and
then shifts by an integer to a valid position, allowing position zero: the lower bound is
`0 ≤ i + r`, following the source's §3 BD-LTL semantics rather than the strict bound printed
in §5. No nonemptiness assumption on propositions or attributes is imposed.
Source: N. Decker, P. Habermehl, M. Leucker and D. Thoma, *Ordered Navigation on
Multi-attributed Data Words*, CONCUR 2014, LNCS 8704, pp. 497–511,
https://doi.org/10.1007/978-3-662-44584-6_34; arXiv:1404.6064v1,
https://arxiv.org/abs/1404.6064v1, §§2, 3 (Definition 1) and 5 (Definition 3). -/
public def_wanted nestedDataSemantics (AP : Type u) (Attr : Type v) (Data : Type d)
    [Finite AP] [Finite Attr] [Infinite Data] [PartialOrder Attr]
    [Fact (Cslib.LTL.Freeze.IsTreeQuasiOrder Attr)] : NestedDataSemantics AP Attr Data

end Cslib.Logic.NestedDataLTLWanted
