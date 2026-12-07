/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.StrictThreeCategory.Basic

/-!
# Strict three-category basic tests

Consumer checks for the strict core: heterogeneous functor extensionality over
genuinely dependent cell families, packaged category laws through categorical
notation, the generic projection simp surface, and the transport API.
-/

namespace CategoryTheory.StrictThreeCategory.BasicTests

open CategoryTheory

/-- Finite strict 3-category with genuinely dependent cell families: 1-cells
are `Bool` under `xor`; 2-cells are lifted equalities `PLift (f = g)`, hence
empty off-diagonal; 3-cells are lifted equalities `PLift (α = β)` of 2-cells.
Every two- and three-dimensional law holds by proof irrelevance through the
`PLift` subsingleton instance. -/
def BoolEq : StrictThreeCategory.{0, 0, 0, 0} where
  Obj := Unit
  One _ _ := Bool
  Two f g := PLift (f = g)
  Three α β := PLift (α = β)
  idOne _ := false
  compOne f g := f.xor g
  idTwo _ := PLift.up rfl
  compTwoZero := by
    intro a b c f g h k α β
    obtain rfl := α.down
    obtain rfl := β.down
    exact PLift.up rfl
  compTwoOne α β := PLift.up (α.down.trans β.down)
  idThree _ := PLift.up rfl
  compThreeZero := by
    intro a b c f g h k α β γ δ Γ Δ
    obtain rfl := Γ.down
    obtain rfl := Δ.down
    exact PLift.up rfl
  compThreeOne := by
    intro a b f g h α β γ δ Γ Δ
    obtain rfl := Γ.down
    obtain rfl := Δ.down
    exact PLift.up rfl
  compThreeTwo Γ Δ := PLift.up (Γ.down.trans Δ.down)
  oneAssoc := by
    intro a b c d f g h
    cases f <;> cases g <;> cases h <;> rfl
  oneIdLeft := by
    intro a b f
    cases f <;> rfl
  oneIdRight := by
    intro a b f
    cases f <;> rfl
  twoOneAssoc := by
    intros
    exact Subsingleton.elim _ _
  twoOneIdLeft := by
    intros
    exact Subsingleton.elim _ _
  twoOneIdRight := by
    intros
    exact Subsingleton.elim _ _
  twoZeroAssoc := by
    intros
    exact Subsingleton.elim _ _
  twoZeroId := by
    intros
    exact Subsingleton.elim _ _
  twoZeroIdLeft := by
    intros
    exact Subsingleton.elim _ _
  twoZeroIdRight := by
    intros
    exact Subsingleton.elim _ _
  interchangeTwo := by
    intros
    exact Subsingleton.elim _ _
  threeTwoAssoc := by
    intros
    exact Subsingleton.elim _ _
  threeTwoIdLeft := by
    intros
    exact Subsingleton.elim _ _
  threeTwoIdRight := by
    intros
    exact Subsingleton.elim _ _
  threeOneAssoc := by
    intros
    exact Subsingleton.elim _ _
  threeOneIdLeft := by
    intros
    exact Subsingleton.elim _ _
  threeOneIdRight := by
    intros
    exact Subsingleton.elim _ _
  threeOneId := by
    intros
    exact Subsingleton.elim _ _
  threeZeroAssoc := by
    intros
    exact Subsingleton.elim _ _
  threeZeroIdLeft := by
    intros
    exact Subsingleton.elim _ _
  threeZeroIdRight := by
    intros
    exact Subsingleton.elim _ _
  threeZeroId := by
    intros
    exact Subsingleton.elim _ _
  interchangeThreeOneTwo := by
    intros
    exact Subsingleton.elim _ _
  interchangeThreeZeroTwo := by
    intros
    exact Subsingleton.elim _ _
  interchangeThreeZeroOne := by
    intros
    exact Subsingleton.elim _ _

/-- Subsingleton structure on the probe's 2-cells, exposing proof irrelevance
through the `PLift` wrapper to downstream `Subsingleton.elim` uses. -/
private instance {a b : BoolEq.Obj} {f g : BoolEq.One a b} :
    Subsingleton (BoolEq.Two f g) :=
  ⟨fun x y => by cases x; cases y; rfl⟩

/-- Subsingleton structure on the probe's 3-cells. -/
private instance {a b : BoolEq.Obj} {f g : BoolEq.One a b}
    {α β : BoolEq.Two f g} : Subsingleton (BoolEq.Three α β) :=
  ⟨fun x y => by cases x; cases y; rfl⟩

/-- Explicit uniqueness of 2-cells, for functor fields whose anonymous
binders leave metavariables that instance resolution cannot see through. -/
private theorem BoolEq.two_subsingleton {a b : BoolEq.Obj}
    {f g : BoolEq.One a b} (x y : BoolEq.Two f g) : x = y := by
  cases x; cases y; rfl

/-- Explicit uniqueness of 3-cells. -/
private theorem BoolEq.three_subsingleton {a b : BoolEq.Obj}
    {f g : BoolEq.One a b} {α β : BoolEq.Two f g}
    (x y : BoolEq.Three α β) : x = y := by
  cases x; cases y; rfl

/-- Identity-like functor on the dependent probe. -/
def BoolId : StrictThreeFunctor BoolEq BoolEq where
  mapObj _ := ()
  mapOne b := b
  mapTwo α := α
  mapThree Γ := Γ
  mapIdOne _ := rfl
  mapCompOne _ _ := rfl
  mapIdTwo _ := BoolEq.two_subsingleton _ _
  mapCompTwoOne _ _ := BoolEq.two_subsingleton _ _
  mapCompTwoZero _ _ := BoolEq.two_subsingleton _ _
  mapIdThree := by intros; apply BoolEq.three_subsingleton
  mapCompThreeTwo _ _ := by apply BoolEq.three_subsingleton
  mapCompThreeOne _ _ := by apply BoolEq.three_subsingleton
  mapCompThreeZero _ _ := by apply BoolEq.three_subsingleton

/-- Pointwise-equal variant: `b.xor false` is `b` propositionally
(`Bool.xor_false`) but not definitionally, so every `HEq` layer of
`StrictThreeFunctor.ext` is genuinely exercised. -/
def BoolXor : StrictThreeFunctor BoolEq BoolEq where
  mapObj _ := ()
  mapOne b := b.xor false
  mapTwo α := PLift.up (congrArg (fun b => b.xor false) α.down)
  mapThree Γ :=
    PLift.up (BoolEq.two_subsingleton (a := ()) (b := ()) _ _)
  mapIdOne _ := rfl
  mapCompOne f g := by cases f <;> cases g <;> rfl
  mapIdTwo _ := BoolEq.two_subsingleton _ _
  mapCompTwoOne _ _ := BoolEq.two_subsingleton _ _
  mapCompTwoZero _ _ := BoolEq.two_subsingleton _ _
  mapIdThree := BoolEq.three_subsingleton _ _
  mapCompThreeTwo _ _ := BoolEq.three_subsingleton _ _
  mapCompThreeOne _ _ := BoolEq.three_subsingleton _ _
  mapCompThreeZero _ _ := BoolEq.three_subsingleton _ _

-- Heterogeneous `ext` over genuinely dependent families: `mapOne` agrees only
-- propositionally, so `hTwo` and `hThree` are real `HEq` goals discharged by
-- aligning the earlier maps, not reflexive closes over constant families.
-- Catches an `Eq`-instead-of-`HEq` signature regression and dropped
-- `hTwo`/`hThree` hypotheses.
example : BoolId = BoolXor := by
  apply StrictThreeFunctor.ext
  · intro a
    rfl
  · intro a b f
    cases f <;> exact HEq.rfl
  · intro a b f g α
    obtain rfl := α.down
    cases f <;> exact Subsingleton.helim rfl _ _
  · intro a b f g α β Γ
    obtain rfl := Γ.down
    obtain rfl := α.down
    cases f <;> exact Subsingleton.helim rfl _ _

-- Left identity through the `ext` tactic and categorical notation. The `show`
-- views the goal through the `Hom` wrapper (which `𝟙`/`≫` elaborate to) at
-- head-constant `StrictThreeFunctor`, where the `ext` tactic's lemma lookup
-- finds the `@[ext]` lemma; `apply StrictThreeFunctor.ext` below covers such
-- goals without the `show`.
-- Catches `Category` id/comp mis-wiring in consumer position.
example (C D : StrictThreeCategory) (F : C ⟶ D) : 𝟙 C ≫ F = F := by
  show StrictThreeFunctor.comp (StrictThreeFunctor.id C) F = F
  ext
  · rfl
  · exact HEq.rfl
  · exact HEq.rfl
  · exact HEq.rfl

-- Right identity in categorical notation.
-- Catches swapped `comp` argument order in consumer position.
example (C D : StrictThreeCategory) (F : C ⟶ D) : F ≫ 𝟙 D = F := by
  apply StrictThreeFunctor.ext
  · intro a
    rfl
  · intro a b f
    exact HEq.rfl
  · intro a b f g α
    exact HEq.rfl
  · intro a b f g α β Γ
    exact HEq.rfl

-- Associativity over three generic functors: diagrammatic order is load-bearing.
-- Catches associativity proved at the wrong level in consumer position.
example (A B C D : StrictThreeCategory) (F : A ⟶ B) (G : B ⟶ C)
    (H : C ⟶ D) : (F ≫ G) ≫ H = F ≫ (G ≫ H) := by
  apply StrictThreeFunctor.ext
  · intro a
    rfl
  · intro a b f
    exact HEq.rfl
  · intro a b f g α
    exact HEq.rfl
  · intro a b f g α β Γ
    exact HEq.rfl

-- Generic projection simp: 1-cell left unit over an arbitrary strict
-- 3-category. Catches removal of the `oneIdLeft` projection simp attribute.
example (C : StrictThreeCategory) {a b : C.Obj} (f : C.One a b) :
    C.compOne (C.idOne a) f = f := by
  simp

-- Generic projection simp: 1-cell right unit.
-- Catches removal of the `oneIdRight` projection simp attribute.
example (C : StrictThreeCategory) {a b : C.Obj} (f : C.One a b) :
    C.compOne f (C.idOne b) = f := by
  simp

-- Generic projection simp: homogeneous functor preservation of `compOne`.
-- Catches removal of the `mapCompOne` projection simp attribute.
example (C D : StrictThreeCategory) (F : C ⟶ D) {a b c : C.Obj}
    (f : C.One a b) (g : C.One b c) :
    F.mapOne (C.compOne f g) = D.compOne (F.mapOne f) (F.mapOne g) := by
  simp

-- Generic projection simp: homogeneous functor preservation of `idTwo`.
-- Catches removal of the `mapIdTwo` projection simp attribute.
example (C D : StrictThreeCategory) (F : C ⟶ D) {a b : C.Obj}
    (f : C.One a b) :
    F.mapTwo (C.idTwo f) = D.idTwo (F.mapOne f) := by
  simp

/-- One-object, one-1-cell, one-2-cell strict 3-category with observable `Bool`
top payload under `xor`. Lower cells are all `Unit`, so every one- and
two-dimensional law holds by `rfl`; the three top compositions are all `xor`
with identity `false`, and their associativity, unit, and interchange laws
hold by case analysis on the `Bool` payload. Unlike `BoolEq`, `Three` is not a
subsingleton, so equations between 3-cells test genuine values. -/
def BoolTop : StrictThreeCategory.{0, 0, 0, 0} where
  Obj := Unit
  One _ _ := Unit
  Two _ _ := Unit
  Three _ _ := Bool
  idOne _ := ()
  compOne _ _ := ()
  idTwo _ := ()
  compTwoZero _ _ := ()
  compTwoOne _ _ := ()
  idThree _ := false
  compThreeZero Γ Δ := Γ.xor Δ
  compThreeOne Γ Δ := Γ.xor Δ
  compThreeTwo Γ Δ := Γ.xor Δ
  oneAssoc _ _ _ := rfl
  oneIdLeft _ := rfl
  oneIdRight _ := rfl
  twoOneAssoc _ _ _ := rfl
  twoOneIdLeft _ := rfl
  twoOneIdRight _ := rfl
  twoZeroAssoc _ _ _ := rfl
  twoZeroId := rfl
  twoZeroIdLeft _ := rfl
  twoZeroIdRight _ := rfl
  interchangeTwo _ _ _ _ := rfl
  threeTwoAssoc Γ Δ Ε := by cases Γ <;> cases Δ <;> cases Ε <;> rfl
  threeTwoIdLeft Γ := by cases Γ <;> rfl
  threeTwoIdRight Γ := by cases Γ <;> rfl
  threeOneAssoc Γ Δ Ε := by cases Γ <;> cases Δ <;> cases Ε <;> rfl
  threeOneIdLeft Δ := by cases Δ <;> rfl
  threeOneIdRight Γ := by cases Γ <;> rfl
  threeOneId _ _ := rfl
  threeZeroAssoc Γ Δ Ε := by cases Γ <;> cases Δ <;> cases Ε <;> rfl
  threeZeroIdLeft Γ := by cases Γ <;> rfl
  threeZeroIdRight Γ := by cases Γ <;> rfl
  threeZeroId _ _ := rfl
  interchangeThreeOneTwo Γ Δ Γ' Δ' := by
    cases Γ <;> cases Δ <;> cases Γ' <;> cases Δ' <;> rfl
  interchangeThreeZeroTwo Γ Δ Ε Ζ := by
    cases Γ <;> cases Δ <;> cases Ε <;> cases Ζ <;> rfl
  interchangeThreeZeroOne Γ₁ Δ₁ Γ₂ Δ₂ := by
    cases Γ₁ <;> cases Δ₁ <;> cases Γ₂ <;> cases Δ₂ <;> rfl

/-- Identity strict functor on `BoolTop`: it preserves the top `Bool` payload
definitionally (`mapThree Γ = Γ`). Any drop (constant `false`), replacement,
or negation of the payload changes the observable result below. -/
def BoolTopId : StrictThreeFunctor BoolTop BoolTop where
  mapObj _ := ()
  mapOne _ := ()
  mapTwo _ := ()
  mapThree Γ := Γ
  mapIdOne _ := rfl
  mapCompOne _ _ := rfl
  mapIdTwo _ := rfl
  mapCompTwoOne _ _ := rfl
  mapCompTwoZero _ _ := rfl
  mapIdThree := rfl
  mapCompThreeTwo _ _ := rfl
  mapCompThreeOne _ _ := rfl
  mapCompThreeZero _ _ := rfl

-- Behavioral two-layer transport of an observable payload: `BoolTop.Three` is
-- `Bool`, so `true` is a nonidentity payload distinct from `idThree` (`false`).
-- The 1-cell equality `h : u = ()` for variable `u : Unit` is propositional but
-- not definitional (writing `rfl` for it fails), so `castThreeOver` genuinely
-- retypes the 3-cell across lower boundaries; object endpoints are given
-- explicitly as `(a := ()) (b := ())` so no erased endpoint is inferred.
-- `BoolTopId.mapThree` preserves the payload definitionally. The conclusion
-- `= true` is a concrete `Bool` equation proved by `cases h` then `rfl`, not by
-- subsingleton elimination. It fails if `mapThree` drops (returns `false`),
-- negates (`!true = false`), replaces, or if the cast corrupts the payload,
-- and it does not restate `mapCastThree` / `mapCastThreeOver`, which only
-- commute maps with casts.
example (u : BoolTop.One () ()) (h : u = ()) :
    BoolTopId.mapThree
      (BoolTop.castThreeOver (a := ()) (b := ()) (f := u) (f' := ()) (g := u)
        (g' := ()) h h (α := ()) (β := ()) true) = true := by
  cases h
  rfl

-- The `Two` family genuinely varies with its indices: the off-diagonal hom is
-- empty. Catches a constant-family regression.
example : BoolEq.Two (a := ()) (b := ()) false true → False :=
  fun h => Bool.noConfusion h.down

-- The `Three` family is indexed by its 2-cell endpoints: a proof `α = β`
-- itself serves as a 3-cell. Catches a collapsed-index regression.
example {f g : BoolEq.One () ()} {α β : BoolEq.Two f g} (h : α = β) :
    BoolEq.Three α β :=
  PLift.up h

end CategoryTheory.StrictThreeCategory.BasicTests
