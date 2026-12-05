/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted

/-!
# The calculus D<:

`D_{<:}` is the fragment of dependent object types with type declarations bounded below
and above, path types over a single type label, and dependent function types. Its syntax
is `Ty` (types), `Tm` (terms) and `Ctx` (contexts), all with de Bruijn indices, so
`α`-conversion is definitional equality. Its mutually recursive typing and subtyping
judgments are the mutual inductives `Typing` and `Subtyping`; `calculus` packages them
as the two fields of `Judgments`, pinned by equality to exactly those inductives.
-/

public section

namespace Cslib.DSub

/-- Variables of `D_{<:}`, as de Bruijn indices: `0` is the most recently bound variable.
The source writes `x`, `y`, `z`; here they are indices into `Ctx`. -/
abbrev Var := Nat

/-- Free variables through a binder: drop `0` (the bound variable) and decrement every
other index. Used by `Ty.fv` under `Ty.all`. -/
def lowerFv : List Var → List Var
  | [] => []
  | 0 :: is => lowerFv is
  | (i + 1) :: is => i :: lowerFv is

/-- Types of `D_{<:}`: the top type `⊤` (`top`), the bottom type `⊥` (`bot`), type
declarations `{A : S .. U}` bounded below by `S` and above by `U` (`typDecl`), path types
`x.A` selecting the single type label `A` of variable `x` (`path`; the label is fixed, so
it is not stored), and dependent function types `∀(x : S) U` (`all`), with the bound
variable as index `0` in `U`. -/
inductive Ty where
  | top : Ty
  | bot : Ty
  | typDecl : Ty → Ty → Ty
  | path : Var → Ty
  /-- `all S U` is `∀(x : S) U`, with `x` as index `0` in `U`. -/
  | all : Ty → Ty → Ty

/-- Terms of `D_{<:}`: variables (`var`), type tags `{A = T}` (`typTag`), lambda
abstractions `λ(x : T) t` (`lam`), applications `x y` of a variable to a variable (`app`),
and let bindings `let x = t in u` (`letIn`). The values are the type tags and the
lambdas (`Tm.IsValue`). -/
inductive Tm where
  | var : Var → Tm
  | typTag : Ty → Tm
  /-- `lam S t` is `λ(x : S) t`, with `x` as index `0` in `t`. -/
  | lam : Ty → Tm → Tm
  /-- `app x y` is `x y`: only a variable applied to a variable. -/
  | app : Var → Var → Tm
  /-- `letIn t u` is `let x = t in u`, with `x` as index `0` in `u`. -/
  | letIn : Tm → Tm → Tm

/-- Values of `D_{<:}`: the type tags `{A = T}` and the lambdas `λ(x : T) t`. -/
def Tm.IsValue : Tm → Prop
  | .typTag _ => True
  | .lam _ _ => True
  | _ => False

/-- Contexts of `D_{<:}`: lists of types whose head is the most recent binding. Extending
`Γ` by `x : S` is `S :: Γ`; since bindings are positional, duplicate names are
impossible. `Γ(x)` is the partial lookup `Ctx.lookup`. -/
abbrev Ctx := List Ty

/-- Context lookup: `Γ.lookup x` is the type of variable `x` in `Γ`, or `none` when `x`
is out of bounds. This is the source's partial `Γ(x)`. -/
def Ctx.lookup (Γ : Ctx) (x : Var) : Option Ty := Γ[x]?

/-- Free variables of a type, as a list of de Bruijn indices: every index occurring in
`path` outside the binders above it, with bound variables removed and the rest
decremented (`lowerFv`). Used by the `Let` side condition `0 ∉ Ty.fv U`. -/
def Ty.fv : Ty → List Var
  | .top => []
  | .bot => []
  | .typDecl S U => Ty.fv S ++ Ty.fv U
  | .path i => [i]
  | .all S U => Ty.fv S ++ lowerFv (Ty.fv U)

/-- Shifting de Bruijn indices in a type: `Ty.lift d c T` adds `d` to every free index
`i ≥ c` of `T` and leaves indices `i < c` unchanged. The cutoff goes up by one under
each `Ty.all` (in the codomain, not the domain). Used by `Typing.var` to bring a
looked-up type to the current scope. -/
def Ty.lift (d c : Nat) : Ty → Ty
  | .top => .top
  | .bot => .bot
  | .typDecl S U => .typDecl (Ty.lift d c S) (Ty.lift d c U)
  | .path i => if i < c then .path i else .path (i + d)
  | .all S U => .all (Ty.lift d c S) (Ty.lift d (c + 1) U)

/-- Substitution of a variable in a type: `Ty.substVar k y T` replaces index `k` by
variable `y` and lowers every index above `k` by one; `y` is lifted under binders. The
`All-E` conclusion `U_y` is `Ty.substVar 0 y U`: the bound variable becomes `y`. -/
def Ty.substVar (k y : Nat) : Ty → Ty
  | .top => .top
  | .bot => .bot
  | .typDecl S U => .typDecl (Ty.substVar k y S) (Ty.substVar k y U)
  | .path i =>
    if i < k then .path i else if i = k then .path y else .path (i - 1)
  | .all S U => .all (Ty.substVar k y S) (Ty.substVar (k + 1) (y + 1) U)

/-- Lowering a type out of a binder: `Ty.lower c T` removes index `c` and decrements
every index above it. Meaningful when `c` is not free; for the `Let` conclusion
`Ty.lower 0 U`, the side condition `0 ∉ Ty.fv U` makes the removal vacuous. -/
def Ty.lower (c : Nat) : Ty → Ty
  | .top => .top
  | .bot => .bot
  | .typDecl S U => .typDecl (Ty.lower c S) (Ty.lower c U)
  | .path i => if i < c then .path i else .path (i - 1)
  | .all S U => .all (Ty.lower c S) (Ty.lower (c + 1) U)

mutual

/-- **Typing judgment of `D_{<:}`.** `Typing Γ t T` (`Γ ⊢ t : T`) and
`Subtyping Γ S U` (`Γ ⊢ S <: U`) are defined together as the least relations closed
under the following rules.

* Variables: if `Γ.lookup x` is `some A`, then `Γ ⊢ x : A` lifted to the current scope.
* Subsumption: if `Γ ⊢ t : S` and `Γ ⊢ S <: U`, then `Γ ⊢ t : U`.
* All-I: if `S :: Γ ⊢ t : U`, then `Γ ⊢ λ(x : S) t : ∀(x : S) U`.
* All-E: if `Γ ⊢ x : ∀(z : S) U` and `Γ ⊢ y : S`, then `Γ ⊢ x y : U_y`.
* Typ-I: `Γ ⊢ {A = T} : {A : T .. T}`.
* Let: if `Γ ⊢ t : S`, `0 ∉ Ty.fv U` and `S :: Γ ⊢ u : U`, then
  `Γ ⊢ let x = t in u : U` lowered to `Γ`.
-/
inductive Typing : Ctx → Tm → Ty → Prop where
  /-- (Var) `Γ ⊢ x : Γ(x)`, with the looked-up type lifted to scope. -/
  | var {Γ : Ctx} {x : Var} {A : Ty} :
      Γ.lookup x = some A → Typing Γ (.var x) (Ty.lift (x + 1) 0 A)
  /-- (Sub) From `Γ ⊢ t : S` and `Γ ⊢ S <: U`, `Γ ⊢ t : U`. -/
  | sub {Γ : Ctx} {t : Tm} {S U : Ty} :
      Typing Γ t S → Subtyping Γ S U → Typing Γ t U
  /-- (All-I) From `Γ; x : S ⊢ t : U`, `Γ ⊢ λ(x : S) t : ∀(x : S) U`. -/
  | allI {Γ : Ctx} {S : Ty} {t : Tm} {U : Ty} :
      Typing (S :: Γ) t U → Typing Γ (.lam S t) (.all S U)
  /-- (All-E) From `Γ ⊢ x : ∀(z : S) U` and `Γ ⊢ y : S`, `Γ ⊢ x y : U_y`. -/
  | allE {Γ : Ctx} {x y : Var} {S U : Ty} :
      Typing Γ (.var x) (.all S U) → Typing Γ (.var y) S →
      Typing Γ (.app x y) (Ty.substVar 0 y U)
  /-- (Typ-I) `Γ ⊢ {A = T} : {A : T .. T}`. -/
  | typI {Γ : Ctx} {T : Ty} : Typing Γ (.typTag T) (.typDecl T T)
  /-- (Let) From `Γ ⊢ t : S`, `x ∉ fv(U)` and `Γ; x : S ⊢ u : U`,
  `Γ ⊢ let x = t in u : U`. -/
  | let_ {Γ : Ctx} {S : Ty} {t u : Tm} {U : Ty} :
      Typing Γ t S → 0 ∉ Ty.fv U → Typing (S :: Γ) u U →
      Typing Γ (.letIn t u) (Ty.lower 0 U)

/-- **Subtyping judgment of `D_{<:}`.** `Subtyping Γ S U` (`Γ ⊢ S <: U`) and
`Typing Γ t T` (`Γ ⊢ t : T`) are defined together as the least relations closed under
the following rules.

* Top: `Γ ⊢ T <: ⊤`.
* Bot: `Γ ⊢ ⊥ <: T`.
* Refl: `Γ ⊢ T <: T`.
* Bnd: from `Γ ⊢ S₂ <: S₁` and `Γ ⊢ U₁ <: U₂`,
  `Γ ⊢ {A : S₁ .. U₁} <: {A : S₂ .. U₂}`.
* All: from `Γ ⊢ S₂ <: S₁` and `Γ; x : S₂ ⊢ U₁ <: U₂`,
  `Γ ⊢ ∀(x : S₁) U₁ <: ∀(x : S₂) U₂`.
* Sel1: from `Γ ⊢ x : {A : S .. U}`, `Γ ⊢ S <: x.A`.
* Sel2: from `Γ ⊢ x : {A : S .. U}`, `Γ ⊢ x.A <: U`.
* Trans: from `Γ ⊢ S <: T` and `Γ ⊢ T <: U`, `Γ ⊢ S <: U`.
-/
inductive Subtyping : Ctx → Ty → Ty → Prop where
  /-- (Top) `Γ ⊢ T <: ⊤`. -/
  | top {Γ : Ctx} {T : Ty} : Subtyping Γ T .top
  /-- (Bot) `Γ ⊢ ⊥ <: T`. -/
  | bot {Γ : Ctx} {T : Ty} : Subtyping Γ .bot T
  /-- (Refl) `Γ ⊢ T <: T`. -/
  | refl {Γ : Ctx} {T : Ty} : Subtyping Γ T T
  /-- (Bnd) From `Γ ⊢ S₂ <: S₁` and `Γ ⊢ U₁ <: U₂`,
  `Γ ⊢ {A : S₁ .. U₁} <: {A : S₂ .. U₂}`. -/
  | bnd {Γ : Ctx} {S₁ S₂ U₁ U₂ : Ty} :
      Subtyping Γ S₂ S₁ → Subtyping Γ U₁ U₂ →
      Subtyping Γ (.typDecl S₁ U₁) (.typDecl S₂ U₂)
  /-- (All) From `Γ ⊢ S₂ <: S₁` and `Γ; x : S₂ ⊢ U₁ <: U₂`,
  `Γ ⊢ ∀(x : S₁) U₁ <: ∀(x : S₂) U₂`. -/
  | all {Γ : Ctx} {S₁ S₂ U₁ U₂ : Ty} :
      Subtyping Γ S₂ S₁ → Subtyping (S₂ :: Γ) U₁ U₂ →
      Subtyping Γ (.all S₁ U₁) (.all S₂ U₂)
  /-- (Sel1) From `Γ ⊢ x : {A : S .. U}`, `Γ ⊢ S <: x.A`. -/
  | sel1 {Γ : Ctx} {x : Var} {S U : Ty} :
      Typing Γ (.var x) (.typDecl S U) → Subtyping Γ S (.path x)
  /-- (Sel2) From `Γ ⊢ x : {A : S .. U}`, `Γ ⊢ x.A <: U`. -/
  | sel2 {Γ : Ctx} {x : Var} {S U : Ty} :
      Typing Γ (.var x) (.typDecl S U) → Subtyping Γ (.path x) U
  /-- (Trans) From `Γ ⊢ S <: T` and `Γ ⊢ T <: U`, `Γ ⊢ S <: U`. -/
  | trans {Γ : Ctx} {S T U : Ty} :
      Subtyping Γ S T → Subtyping Γ T U → Subtyping Γ S U

end

/-- The typing and subtyping judgments of `D_{<:}`, pinned to exactly the mutual
inductives `Typing` and `Subtyping`: the least relations closed under the rules above.
Any inhabitant's fields are equal to them. -/
structure Judgments where
  /-- `typing Γ t T` is `Γ ⊢ t : T`. -/
  typing : Ctx → Tm → Ty → Prop
  /-- `subtyping Γ S U` is `Γ ⊢ S <: U`. -/
  subtyping : Ctx → Ty → Ty → Prop
  /-- `typing` is exactly `Typing`. -/
  typing_eq : typing = Typing
  /-- `subtyping` is exactly `Subtyping`. -/
  subtyping_eq : subtyping = Subtyping

/-- **The calculus `D_{<:}`.** The fragment of dependent object types with type
declarations `{A : S .. U}` bounded below and above, path types `x.A` selecting the
single type label `A` of a variable, and dependent function types; its typing and
subtyping rules below are mutually recursive (`Typing`, `Subtyping`). Variables are
de Bruijn indices (`Var`), so `α`-conversion is definitional equality; contexts (`Ctx`)
are type lists with the most recent binding at the head, so bindings are always
distinct, `Γ(x)` is the partial lookup `Ctx.lookup`, and `Γ; x : S` is `S :: Γ`. Free
variables (`Ty.fv`) and variable substitution (`Ty.substVar`, giving `U_y`) are as usual
for de Bruijn syntax. `typing Γ t T` (written `Γ ⊢ t : T`) and `subtyping Γ S U`
(written `Γ ⊢ S <: U`) are the least relations closed under the following rules, read
inductively.

Typing. (Var) `Γ ⊢ x : Γ(x)`, with the looked-up type lifted to the current scope.
(Sub) From `Γ ⊢ t : S` and `Γ ⊢ S <: U`, `Γ ⊢ t : U`. (All-I) From `Γ; x : S ⊢ t : U`,
`Γ ⊢ λ(x : S) t : ∀(x : S) U`. (All-E) From `Γ ⊢ x : ∀(z : S) U` and `Γ ⊢ y : S`,
`Γ ⊢ x y : U_y`. (Typ-I) `Γ ⊢ {A = T} : {A : T .. T}`. (Let) From `Γ ⊢ t : S`,
`x ∉ fv(U)` and `Γ; x : S ⊢ u : U`, `Γ ⊢ let x = t in u : U` lowered to `Γ`.

Subtyping. (Top) `Γ ⊢ T <: ⊤`. (Bot) `Γ ⊢ ⊥ <: T`. (Refl) `Γ ⊢ T <: T`. (Bnd) From
`Γ ⊢ S₂ <: S₁` and `Γ ⊢ U₁ <: U₂`, `Γ ⊢ {A : S₁ .. U₁} <: {A : S₂ .. U₂}`. (All) From
`Γ ⊢ S₂ <: S₁` and `Γ; x : S₂ ⊢ U₁ <: U₂`, `Γ ⊢ ∀(x : S₁) U₁ <: ∀(x : S₂) U₂`.
(Sel1) From `Γ ⊢ x : {A : S .. U}`, `Γ ⊢ S <: x.A`. (Sel2) From
`Γ ⊢ x : {A : S .. U}`, `Γ ⊢ x.A <: U`. (Trans) From `Γ ⊢ S <: T` and `Γ ⊢ T <: U`,
`Γ ⊢ S <: U`.

The subtyping problem asks, given `Γ`, `S` and `U`, whether `Γ ⊢ S <: U` is derivable;
the typing problem asks, given `Γ`, `t` and `T`, whether `Γ ⊢ t : T` is derivable.

Source: Jason Z. S. Hu and Ondřej Lhoták, "Undecidability of `D_{<:}` and its decidable
fragments", *Proceedings of the ACM on Programming Languages* 4(POPL), 2020,
https://doi.org/10.1145/3371077; read as arXiv:1908.05294v1,
https://arxiv.org/abs/1908.05294v1: the definition of `D_{<:}` (the figure "Definition of
`D_{<:}`" and the definition that follows it) in "Definitions of `F_{<:}` and `D_{<:}`",
after Amin, Grütter, Odersky, Rompf and Stucki. -/
def_wanted calculus : Judgments

end Cslib.DSub
