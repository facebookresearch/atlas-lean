/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.ContextUnification

/-! # Tests for context unification -/

namespace Cslib.AutomatedReasoning.ContextUnification

/-- A signature with a constant `c` (`0`), a unary `f` (`1`) and a binary `g` (`2`). -/
private def ar : Fin 3 → ℕ := Fin.val

private abbrev H := HoleTerm (Fin 3) ar
private abbrev G := GTerm (Fin 3) ar
private abbrev T := Term (Fin 3) ar Unit Unit

/-- The hole `Ω`. -/
private def hole : H := .app none fun i => i.elim0
/-- The constant `c` as a ground term. -/
private def c : G := .app 0 fun i => i.elim0
/-- `g(Ω, Ω)`: a term with two holes, so not a ground context. -/
private def gHoles : H := .app (some 2) fun _ => hole
/-- The ground context `f(Ω)`. -/
private def fCtx : GroundContext (Fin 3) ar := ⟨.app (some 1) fun _ => hole, by decide +kernel⟩

-- The empty context has exactly one hole, and `g(Ω, Ω)` has two.
example : holeCount (Fin 3) ar (emptyContext (Fin 3) ar).1 = 1 := rfl
example : holeCount (Fin 3) ar gHoles = 2 := by decide +kernel

-- `plug` replaces every hole: filling both holes of `g(Ω, Ω)` with `f(Ω)` leaves two holes,
-- and filling them with `c` leaves none.
example : holeCount (Fin 3) ar (plug (Fin 3) ar gHoles fCtx.1) = 2 := by decide +kernel
example : holeCount (Fin 3) ar (plug (Fin 3) ar gHoles (.app (some 0) fun i => i.elim0)) = 0 := by
  decide

-- `plugTerm` fills both holes, giving `g(c, c)` of size 3.
example : termSize (Fin 3) ar (plugTerm (Fin 3) ar gHoles c) = 3 := by decide +kernel

/-- The term `c` over the extended signature. -/
private def cT : T := .app (.inl 0) fun i => i.elim0
/-- The term `X(c)`, for the one context variable `X`. -/
private def xc : T := .app (.inr (.inr ())) fun _ => cT
/-- The term `f(c)`. -/
private def fc : T := .app (.inl 1) fun _ => cT

/-- The substitution sending `X` to the context `ctx`. -/
private def σ (ctx : GroundContext (Fin 3) ar) : Subst (Fin 3) ar Unit Unit :=
  (fun _ => c, fun _ => ctx)

-- `X(c)` under `X ↦ f(Ω)` is `f(c)`, of size 2, and `X` is its one context variable.
example : termSize (Fin 3) ar (applySubst (Fin 3) ar Unit Unit (σ fCtx) xc) = 2 := by decide +kernel
example : cvarsOf (Fin 3) ar Unit Unit xc = [()] := by decide +kernel
example : cvarsOf (Fin 3) ar Unit Unit fc = [] := by decide +kernel

-- `X(c) = f(c)` is solved by `X ↦ f(Ω)`, so the equation is solvable; the solution is nonempty.
private theorem solves : IsSolution (Fin 3) ar Unit Unit (σ fCtx) (xc, fc) := by
  simp only [IsSolution, xc, fc, applySubst, σ, fCtx, plugTerm, hole]

example : Solvable (Fin 3) ar Unit Unit (xc, fc) := ⟨_, solves⟩

/-- The size of `k` applied to `c`, which tells `f(Ω)` from the empty context. -/
private def sizeAtC (k : GroundContext (Fin 3) ar) : ℕ :=
  termSize (Fin 3) ar (plugTerm (Fin 3) ar k.1 c)

example : IsNonempty (Fin 3) ar Unit Unit (σ fCtx) (xc, fc) :=
  ⟨solves, fun ⟨⟩ _ h => absurd (congrArg sizeAtC h) (by decide +kernel)⟩

-- `X(c) = c` is solved by the empty context, but that solution is not nonempty.
private theorem solves_empty :
    IsSolution (Fin 3) ar Unit Unit (σ (emptyContext (Fin 3) ar)) (xc, cT) := by
  simp only [IsSolution, xc, applySubst, σ, emptyContext, plugTerm]

example : ¬ IsNonempty (Fin 3) ar Unit Unit (σ (emptyContext (Fin 3) ar)) (xc, cT) :=
  fun h => h.2 () (.inl (by decide +kernel)) rfl

-- A nonempty solution must still be a solution: `X ↦ f(Ω)` does not solve `X(c) = c`.
example : ¬ IsNonempty (Fin 3) ar Unit Unit (σ fCtx) (xc, cT) := by
  rintro ⟨h, -⟩
  have := congrArg (termSize (Fin 3) ar) h
  revert this
  decide

end Cslib.AutomatedReasoning.ContextUnification
