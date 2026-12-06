/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.LTL.Syntax
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

namespace MathlibExt.Logic.FreezeLTLQuasiOrderedAttributesWanted

/-- The seven constructors of freeze LTL, without primitive truth. -/
inductive Formula (Letter Attr : Type*) where
  | atom (a : Letter)
  | not (φ : Formula Letter Attr)
  | and (φ ψ : Formula Letter Attr)
  | next (φ : Formula Letter Attr)
  | until (φ ψ : Formula Letter Attr)
  | freeze (x : Attr) (φ : Formula Letter Attr)
  | check (x : Attr)

/-- Embed the truth-free fragment of the prerequisite LTL syntax; reject primitive truth. -/
def Formula.ofLTL? {Letter Attr : Type*} : Cslib.LTL.Formula Letter → Option (Formula Letter Attr)
  | .atom a => some (.atom a)
  | .top => none
  | .not φ => do return .not (← ofLTL? φ)
  | .and φ ψ => do return .and (← ofLTL? φ) (← ofLTL? ψ)
  | .next φ => do return .next (← ofLTL? φ)
  | .until φ ψ => do return .until (← ofLTL? φ) (← ofLTL? ψ)

/-- Every check is within the scope of a freeze. -/
def Formula.IsSentence {Letter Attr : Type*} : Formula Letter Attr → Prop
  | .atom _ | .freeze _ _ => True
  | .check _ => False
  | .not φ | .next φ => IsSentence φ
  | .and φ ψ | .until φ ψ => IsSentence φ ∧ IsSentence ψ

/-- A nonempty finite word, with a letter and a complete valuation at each position. -/
def DataWord (Letter Attr Value : Type*) (n : ℕ) :=
  Fin (n + 1) → Letter × (Attr → Value)

/-- A valuation whose domain is the principal downward closure of its root. -/
structure PartialValuation (Attr Value : Type*) [Preorder Attr] where
  root : Attr
  values : Set.Iic root → Value

/-- Restrict a complete valuation to all attributes below a root. -/
def PartialValuation.ofTotal {Attr Value : Type*} [Preorder Attr]
    (d : Attr → Value) (x : Attr) : PartialValuation Attr Value :=
  ⟨x, fun a => d a⟩

/-- Restrict a stored valuation to a principal closure contained in its domain. -/
def PartialValuation.restrict {Attr Value : Type*} [Preorder Attr]
    (r : PartialValuation Attr Value) (y : Set.Iic r.root) : PartialValuation Attr Value :=
  ⟨y.val, fun a => r.values ⟨a.val, le_trans a.property y.property⟩⟩

/-- A bijection of domains preserves and reflects the order and preserves every value. -/
def PartialValuation.Equivalent {Attr Value : Type*} [Preorder Attr]
    (r s : PartialValuation Attr Value) : Prop :=
  ∃ e : Set.Iic r.root ≃o Set.Iic s.root, ∀ a, r.values a = s.values (e a)

/-- The defining clauses of finite-word freeze LTL and of tree-quasi-orderings. -/
structure Specification (Letter Attr Value : Type*) [Preorder Attr] where
  satisfiesAt : {n : ℕ} → DataWord Letter Attr Value n → Formula Letter Attr →
    Fin (n + 1) → Option (PartialValuation Attr Value) → Prop
  atom_iff : ∀ {n : ℕ} (w : DataWord Letter Attr Value n) (a : Letter)
    (i : Fin (n + 1)) (r : Option (PartialValuation Attr Value)),
    satisfiesAt w (.atom a) i r ↔ (w i).1 = a
  not_iff : ∀ {n : ℕ} (w : DataWord Letter Attr Value n) (φ : Formula Letter Attr)
    (i : Fin (n + 1)) (r : Option (PartialValuation Attr Value)),
    satisfiesAt w (.not φ) i r ↔ ¬ satisfiesAt w φ i r
  and_iff : ∀ {n : ℕ} (w : DataWord Letter Attr Value n) (φ ψ : Formula Letter Attr)
    (i : Fin (n + 1)) (r : Option (PartialValuation Attr Value)),
    satisfiesAt w (.and φ ψ) i r ↔ satisfiesAt w φ i r ∧ satisfiesAt w ψ i r
  next_iff : ∀ {n : ℕ} (w : DataWord Letter Attr Value n) (φ : Formula Letter Attr)
    (i : Fin (n + 1)) (r : Option (PartialValuation Attr Value)),
    satisfiesAt w (.next φ) i r ↔
      ∃ j : Fin (n + 1), j.val = i.val + 1 ∧ satisfiesAt w φ j r
  until_iff : ∀ {n : ℕ} (w : DataWord Letter Attr Value n) (φ ψ : Formula Letter Attr)
    (i : Fin (n + 1)) (r : Option (PartialValuation Attr Value)),
    satisfiesAt w (.until φ ψ) i r ↔
      ∃ k : Fin (n + 1), i ≤ k ∧ satisfiesAt w ψ k r ∧
        ∀ j : Fin (n + 1), i ≤ j → j < k → satisfiesAt w φ j r
  freeze_iff : ∀ {n : ℕ} (w : DataWord Letter Attr Value n) (x : Attr)
    (φ : Formula Letter Attr) (i : Fin (n + 1)) (r : Option (PartialValuation Attr Value)),
    satisfiesAt w (.freeze x φ) i r ↔ satisfiesAt w φ i (some (PartialValuation.ofTotal (w i).2 x))
  check_none_iff : ∀ {n : ℕ} (w : DataWord Letter Attr Value n) (x : Attr)
    (i : Fin (n + 1)), satisfiesAt w (.check x) i none ↔ False
  check_some_iff : ∀ {n : ℕ} (w : DataWord Letter Attr Value n) (x : Attr)
    (i : Fin (n + 1)) (r : PartialValuation Attr Value),
    satisfiesAt w (.check x) i (some r) ↔
      ∃ y : Set.Iic r.root, (r.restrict y).Equivalent (PartialValuation.ofTotal (w i).2 x)
  sentence_register_iff : ∀ {n : ℕ} (w : DataWord Letter Attr Value n)
    (φ : Formula Letter Attr) (i : Fin (n + 1))
    (r s : Option (PartialValuation Attr Value)),
    φ.IsSentence → (satisfiesAt w φ i r ↔ satisfiesAt w φ i s)
  satisfies : {n : ℕ} → DataWord Letter Attr Value n → Formula Letter Attr → Prop
  satisfies_iff : ∀ {n : ℕ} (w : DataWord Letter Attr Value n) (φ : Formula Letter Attr),
    satisfies w φ ↔ φ.IsSentence ∧ satisfiesAt w φ 0 none
  satisfiable : Formula Letter Attr → Prop
  satisfiable_iff : ∀ φ : Formula Letter Attr,
    satisfiable φ ↔ ∃ (n : ℕ) (w : DataWord Letter Attr Value n), satisfies w φ
  isTreeQuasiOrder : Prop
  tree_iff : isTreeQuasiOrder ↔ ∀ z : Attr, ∀ x y : Set.Iic z, x ≤ y ∨ y ≤ x
  tree_iff_no_fork : isTreeQuasiOrder ↔
    ¬ ∃ x y z : Attr, x ≤ z ∧ y ≤ z ∧ ¬ x ≤ y ∧ ¬ y ≤ x

/-- Freeze LTL on nonempty finite attributed data words over a finite alphabet, an infinite
data domain and finite quasi-ordered attributes. Freezing stores a whole principal downward
closure; checking matches a restriction of the register by a value-preserving order isomorphism.
Sentences have register-independent semantics, and satisfiability is existence of a finite model.
A tree-quasi-order has totally quasi-ordered principal closures, equivalently no incomparable
attributes below a common attribute. Antisymmetry is not assumed. The empty-register extension
allows sentence satisfaction even for an empty attribute type; the source's clauses for stored
partial valuations are unchanged.

Source: N. Decker and D. Thoma, "On Freeze LTL with Ordered Attributes", FoSSaCS 2016,
LNCS 9634, pp. 269–284, doi:10.1007/978-3-662-49630-5_16; extended version
https://arxiv.org/abs/1504.06355v2, "Semantics and Undecidability of LTL↓qo". -/
def_wanted freezeLTL (Letter Attr Value : Type*) [Finite Letter] [Finite Attr]
    [Infinite Value] [Preorder Attr] : Specification Letter Attr Value

end MathlibExt.Logic.FreezeLTLQuasiOrderedAttributesWanted
