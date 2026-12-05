/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.SmallObject.CellularNormalization.LexicographicDiagram

/-!
# The closed first block of a lexicographic history

The closed prefix through the greatest vertex of the first block is ordered
by that same block. Its order isomorphism reads the original dependent inner
coordinate and puts it back at the original outer bottom. In particular, if
the first block is a completion `WithTop L`, the prefix includes that added
greatest vertex, not the bottom of the next block.
-/

@[expose] public section

namespace CategoryTheory.SmallObject.CellularNormalization.ClosedFirstBlock

universe w w'

variable {J : Type w} [LinearOrder J] [OrderBot J]
  (K : J → Type w') [∀ j, Preorder (K j)] [OrderTop (K ⊥)]

/-- The greatest vertex of the first (outer-bottom) block. -/
abbrev last : Index K := vertex (⊥ : J) (⊤ : K ⊥)

/-- Each vertex of the closed prefix lies in the first original outer fibre. -/
theorem outer_eq (a : Set.Iic (last K)) : (ofLex a.1).1 = (⊥ : J) := by
  have ha : (ofLex a.1).1 < (⊥ : J) ∨
      ∃ h : (ofLex a.1).1 = (⊥ : J), h.rec (ofLex a.1).2 ≤ (⊤ : K ⊥) :=
    Sigma.Lex.le_def.mp a.2
  exact ha.elim (fun lower => (not_lt_of_ge bot_le lower).elim) (fun ⟨h, _⟩ => h)

/-- The original dependent inner coordinate at the first outer index. -/
def decode (a : Set.Iic (last K)) : K ⊥ := (outer_eq K a) ▸ (ofLex a.1).2

/-- Put the inner coordinate back at the literal first outer vertex. -/
def encode (a : K ⊥) : Set.Iic (last K) :=
  ⟨vertex (⊥ : J) a, Sigma.Lex.right _ _ le_top⟩

omit [OrderTop (K ⊥)] [OrderBot J] in
/-- At the same outer coordinate, the original order is exactly the inner order. -/
theorem vertex_le_iff (j : J) (a b : K j) : vertex j a ≤ vertex j b ↔ a ≤ b := by
  constructor
  · intro h
    rcases Sigma.Lex.le_def.mp h with hlt | ⟨heq : j = j, hab⟩
    · exact (lt_irrefl j hlt).elim
    · exact hab
  · exact fun h => Sigma.Lex.right _ _ h

/-- Encoding the decoded coordinate retains the literal outer and inner vertices. -/
theorem encode_decode (a : Set.Iic (last K)) : encode K (decode K a) = a := by
  rcases a with ⟨⟨j, z⟩, h⟩
  have hj : j = (⊥ : J) := outer_eq K ⟨vertex j z, h⟩
  subst j
  rfl

/-- Decoding a vertex of the first block recovers exactly the original coordinate. -/
theorem decode_encode (a : K ⊥) : decode K (encode K a) = a := rfl

/-- The closed prefix through the first block is order-isomorphic to that block. -/
def orderIso : Set.Iic (last K) ≃o K ⊥ where
  toFun := decode K
  invFun := encode K
  left_inv := encode_decode K
  right_inv := decode_encode K
  map_rel_iff' {a b} := by
    change decode K a ≤ decode K b ↔ a.1 ≤ b.1
    have ha := congrArg Subtype.val (encode_decode K a)
    have hb := congrArg Subtype.val (encode_decode K b)
    exact (vertex_le_iff K (⊥ : J) (decode K a) (decode K b)).symm.trans
      (Iff.of_eq (congrArg₂ (· ≤ ·) ha hb))

/-- The maximum of the prefix is the literal greatest vertex of the first block. -/
theorem orderIso_symm_top :
    (orderIso K).symm (⊤ : K ⊥) = ⟨last K, show last K ≤ last K from le_rfl⟩ := rfl

end CategoryTheory.SmallObject.CellularNormalization.ClosedFirstBlock
