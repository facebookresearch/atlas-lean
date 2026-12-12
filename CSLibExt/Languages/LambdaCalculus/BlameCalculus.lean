/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Init

/-!
# The blame calculus and its subtyping judgments

The explicitly casted calculus of Wadler and Findler has closed refinement annotations,
call-by-value evaluation with blame, and four subtyping judgments. It is distinct from the
cast-free gradual source calculus. A positive subtype is not necessarily compatible with
its supertype: Figure 5 permits a negative domain premise between different base types.

## References

* Philip Wadler and Robert Bruce Findler, *Well-Typed Programs Can't Be Blamed*, ESOP 2009,
  LNCS 5502, pp. 1–16, [§3 and Figures 3–5](https://doi.org/10.1007/978-3-642-00590-9_1).
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.BlameCalculus

/-- Base types of the blame calculus: Booleans, integers, and optional additional base types.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.1 and Figure 3. -/
inductive BaseTy where
  | bool
  | int
  | extra (tag : Nat)
  deriving DecidableEq

/-- A blame label has a complement; taking the complement twice returns the original label.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §2.1 (involutive negation of labels). -/
structure LabelOps (Label : Type) where
  /-- The complement reverses which side of a cast bears blame. -/
  complement : Label → Label
  /-- Complementation is involutive. -/
  complement_complement (p : Label) : complement (complement p) = p

/-- Constants include the built-in literals and arithmetic operations, their partially applied
forms, and a denumerable supply of names for additional primitives.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.1 and §3.2, reduction rule (1). -/
inductive Constant where
  | bool (b : Bool)
  | int (i : Int)
  | add
  | sub
  | ge
  | addLeft (i : Int)
  | subLeft (i : Int)
  | geLeft (i : Int)
  | extra (tag : Nat)

mutual

/-- Blame-calculus types are base types, `Dyn`, arrows, and base-type refinements. The predicate
of a refinement is an object-language term with its own binder at de Bruijn index zero.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.1 and Figure 3. The use of de Bruijn
indices for the refinement binder is derived here. -/
inductive Ty (Label : Type) where
  | base (b : BaseTy)
  | dyn
  | arrow (dom cod : Ty Label)
  | refine (b : BaseTy) (predicate : Term Label)

/-- Blame-calculus terms use de Bruijn variables. The source forms are variables, constants,
annotated abstractions, applications, and labelled casts (target before source). Evaluation can
also tag a value with a ground or refinement type, or test a refinement predicate before tagging
a value. A refinement predicate stored in a tag or test binds index zero in its own scope.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), Figures 3 and 4. The representation of
binders and tags is derived here. -/
inductive Term (Label : Type) where
  | var (index : Nat)
  | const (c : Constant)
  | lam (param : Ty Label) (body : Term Label)
  | app (fn arg : Term Label)
  | cast (target source : Ty Label) (label : Label) (arg : Term Label)
  | tagDyn (ground : Ty Label) (arg : Term Label)
  | tagRefine (b : BaseTy) (predicate arg : Term Label)
  | test (condition : Term Label) (label : Label) (b : BaseTy) (predicate arg : Term Label)

end

variable {Label : Type}

/-- `Bool` in the calculus.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.1 and Figure 3. -/
abbrev boolTy : Ty Label := .base .bool

/-- `Int` in the calculus.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.1 and Figure 3. -/
abbrev intTy : Ty Label := .base .int

/-- The ground function type used to tag functions injected into `Dyn`.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.2 and Figure 4. -/
abbrev dynArrow : Ty Label := .arrow .dyn .dyn

/-- Ground types are the base types and `Dyn → Dyn`.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.2 and Figure 4. -/
inductive Ground : Ty Label → Prop
  | base (b : BaseTy) : Ground (.base b)
  | arrow : Ground dynArrow

/-- Compatibility relates each base type to itself, any type to `Dyn` in either
order, and arrows with compatible domains and codomains. A refinement is compared using its
base type rather than its predicate.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.1 and Figure 3. -/
inductive Compatible : Ty Label → Ty Label → Prop
  | base (b : BaseTy) : Compatible (.base b) (.base b)
  | dynLeft (t : Ty Label) : Compatible .dyn t
  | dynRight (s : Ty Label) : Compatible s .dyn
  | arrow {a b c d : Ty Label} :
      Compatible a c → Compatible b d → Compatible (.arrow a b) (.arrow c d)
  | refineLeft {b : BaseTy} {p : Term Label} {t : Ty Label} :
      Compatible (.base b) t → Compatible (.refine b p) t
  | refineRight {s : Ty Label} {b : BaseTy} {p : Term Label} :
      Compatible s (.base b) → Compatible s (.refine b p)

/-- Compatibility is reflexive, including on refinement types.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.1 (reflexivity of compatibility). -/
theorem Compatible.refl (t : Ty Label) : Compatible t t :=
  match t with
  | .base b => .base b
  | .dyn => .dynLeft _
  | .arrow a b => .arrow (refl a) (refl b)
  | .refine b _ => .refineLeft (.refineRight (.base b))
termination_by structural t

/-- Compatibility is symmetric.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.1 (symmetry of compatibility). -/
theorem Compatible.symm {s t : Ty Label} (h : Compatible s t) : Compatible t s := by
  induction h with
  | base b => exact .base b
  | dynLeft t => exact .dynRight t
  | dynRight s => exact .dynLeft s
  | arrow _ _ h₁ h₂ => exact .arrow h₁ h₂
  | refineLeft _ ih => exact .refineRight ih
  | refineRight _ ih => exact .refineLeft ih

/-- Compatibility is not transitive.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.1 (failure of transitivity of
compatibility). -/
theorem Compatible.not_transitive :
    ¬ (∀ ⦃s t u : Ty Label⦄, Compatible s t → Compatible t u → Compatible s u) := by
  intro h
  have hbad : Compatible (boolTy : Ty Label) intTy := h (.dynRight _) (.dynLeft _)
  cases hbad

/-- Renames the ambient de Bruijn variables of a term. Type annotations, including the bound
predicate of a refinement tag or test, are independent of the surrounding term context.

Source: derived here. -/
def Term.rename (ρ : Nat → Nat) (t : Term Label) : Term Label :=
  match t with
  | .var n => .var (ρ n)
  | .const c => .const c
  | .lam a body => .lam a (body.rename fun | 0 => 0 | n + 1 => ρ n + 1)
  | .app f a => .app (f.rename ρ) (a.rename ρ)
  | .cast t s p a => .cast t s p (a.rename ρ)
  | .tagDyn g a => .tagDyn g (a.rename ρ)
  | .tagRefine b p a => .tagRefine b p (a.rename ρ)
  | .test c p b pred a => .test (c.rename ρ) p b pred (a.rename ρ)
termination_by structural t

/-- Capture-avoiding substitution for the ambient variables, shifting substituted terms when
crossing a binder. Independently scoped refinement annotations are left unchanged.

Source: derived here. -/
def Term.subst (σ : Nat → Term Label) (t : Term Label) : Term Label :=
  match t with
  | .var n => σ n
  | .const c => .const c
  | .lam a body => .lam a (body.subst fun | 0 => .var 0 | n + 1 => (σ n).rename Nat.succ)
  | .app f a => .app (f.subst σ) (a.subst σ)
  | .cast t s p a => .cast t s p (a.subst σ)
  | .tagDyn g a => .tagDyn g (a.subst σ)
  | .tagRefine b p a => .tagRefine b p (a.subst σ)
  | .test c p b pred a => .test (c.subst σ) p b pred (a.subst σ)
termination_by structural t

/-- Substitute for a term's outermost binder and lower the other free variable indices.

Source: derived here. -/
def Term.instantiate (body arg : Term Label) : Term Label :=
  body.subst fun | 0 => arg | n + 1 => .var n

/-- A constant's declared type is either a base type or a function type, never `Dyn` or a
refinement at its outermost constructor.

Source: derived here to represent the constant-type convention of P. Wadler and R. B. Findler,
*Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.1. -/
inductive ConstantTy (Label : Type) where
  | base (b : BaseTy)
  | arrow (dom cod : Ty Label)

/-- The corresponding ordinary type of a constant.

Source: derived here. -/
def ConstantTy.toTy : ConstantTy Label → Ty Label
  | .base b => .base b
  | .arrow a b => .arrow a b

/-- A signature optionally supplies a type and a one-step interpretation for each extra
constant name. `none` as a type means the constant is not declared in the signature. The
built-in constants and their interpretations do not depend on these extensions.

Source: derived here to represent the primitive signature of P. Wadler and R. B. Findler,
*Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §§3.1–3.2. -/
structure Signature (Label : Type) where
  /-- The declared type of an extra constant, if any. -/
  extraType : Nat → Option (ConstantTy Label) := fun _ => none
  /-- The term returned by applying an extra function constant to a value. -/
  extraApp : Nat → Term Label → Option (Term Label) := fun _ _ => none

/-- The type assigned to a built-in or declared extra constant.

Source: derived here to represent the constant type assignment of P. Wadler and R. B. Findler,
*Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.1. -/
def Signature.typeOf (sig : Signature Label) : Constant → Option (Ty Label)
  | .bool _ => some boolTy
  | .int _ => some intTy
  | .add | .sub => some (.arrow intTy (.arrow intTy intTy))
  | .ge => some (.arrow intTy (.arrow intTy boolTy))
  | .addLeft _ | .subLeft _ => some (.arrow intTy intTy)
  | .geLeft _ => some (.arrow intTy boolTy)
  | .extra tag => (sig.extraType tag).map ConstantTy.toTy

/-- Primitive call-by-value application. In particular, integer comparison computes `i ≥ j`;
partially applied arithmetic and comparison operators are themselves constants.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.1 and §3.2, reduction rule (1). The Lean
implementation of the built-in operations is derived here. -/
def Signature.apply (sig : Signature Label) : Constant → Term Label → Option (Term Label)
  | .add, .const (.int i) => some (.const (.addLeft i))
  | .sub, .const (.int i) => some (.const (.subLeft i))
  | .ge, .const (.int i) => some (.const (.geLeft i))
  | .addLeft i, .const (.int j) => some (.const (.int (i + j)))
  | .subLeft i, .const (.int j) => some (.const (.int (i - j)))
  | .geLeft i, .const (.int j) => some (.const (.bool (decide (j ≤ i))))
  | .extra tag, v => sig.extraApp tag v
  | _, _ => none

/-- Values are variables, constants, abstractions, delayed casts between arrow
types on a value, and ground or refinement tags on a value.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.2 and Figure 4. -/
inductive Value : Term Label → Prop
  | var (n : Nat) : Value (.var n)
  | const (c : Constant) : Value (.const c)
  | lam (a : Ty Label) (body : Term Label) : Value (.lam a body)
  | arrowCast {a b c d : Ty Label} {p : Label} {v : Term Label} :
      Value v → Value (.cast (.arrow c d) (.arrow a b) p v)
  | tagDyn {g : Ty Label} {v : Term Label} : Ground g → Value v → Value (.tagDyn g v)
  | tagRefine {b : BaseTy} {pred v : Term Label} : Value v → Value (.tagRefine b pred v)

/-- An evaluation step returns either a term or blame at a label. Blame is terminal.

Source: derived here to represent the reduction results of P. Wadler and R. B. Findler,
*Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.2. -/
inductive Result (Label : Type) where
  | term (t : Term Label)
  | blame (p : Label)

/-- Fill an evaluation context with a resulting term, or propagate blame unchanged.

Source: derived here from the evaluation contexts and blame rules of P. Wadler and R. B.
Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), Figure 4. -/
def Result.map (f : Term Label → Term Label) : Result Label → Result Label
  | .term t => .term (f t)
  | .blame p => .blame p

/-- Strict one-step reduction. In an application of a function cast, the cast on the
argument reverses direction and takes the complement of the original blame label. A failed
ground-tag match or a false refinement test blames the original label. The four congruence
rules evaluate the function, the argument of a value, a cast's operand, or a test's condition;
blame propagates through each of these contexts.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.2 and Figure 4. -/
inductive Step (sig : Signature Label) (labels : LabelOps Label) : Term Label → Result Label → Prop
  | appFn {f a : Term Label} {r : Result Label} :
      Step sig labels f r → Step sig labels (.app f a) (r.map (fun t => .app t a))
  | appArg {f a : Term Label} {r : Result Label} :
      Value f → Step sig labels a r → Step sig labels (.app f a) (r.map (.app f))
  | castArg {s t : Ty Label} {p : Label} {a : Term Label} {r : Result Label} :
      Step sig labels a r → Step sig labels (.cast t s p a) (r.map (.cast t s p))
  | testCond {cond pred v : Term Label} {p : Label} {b : BaseTy} {r : Result Label} :
      Value v → Step sig labels cond r →
      Step sig labels (.test cond p b pred v) (r.map (fun t => .test t p b pred v))
  | primitive {c : Constant} {v t : Term Label} :
      Value v → sig.apply c v = some t → Step sig labels (.app (.const c) v) (.term t)
  | beta {a : Ty Label} {body v : Term Label} :
      Value v → Step sig labels (.app (.lam a body) v) (.term (body.instantiate v))
  | baseCast {b : BaseTy} {p : Label} {v : Term Label} :
      Value v → Step sig labels (.cast (.base b) (.base b) p v) (.term v)
  | arrowCast {a b c d : Ty Label} {p : Label} {v w : Term Label} :
      Value v → Value w → Step sig labels (.app (.cast (.arrow c d) (.arrow a b) p v) w)
        (.term (.cast d b p (.app v (.cast a c (labels.complement p) w))))
  | dynId {p : Label} {v : Term Label} :
      Value v → Step sig labels (.cast .dyn .dyn p v) (.term v)
  | toDynBase {b : BaseTy} {p : Label} {v : Term Label} :
      Value v → Step sig labels (.cast .dyn (.base b) p v) (.term (.tagDyn (.base b) v))
  | toDynArrow {a b : Ty Label} {p : Label} {v : Term Label} :
      Value v → Step sig labels (.cast .dyn (.arrow a b) p v)
        (.term (.tagDyn dynArrow (.cast dynArrow (.arrow a b) p v)))
  | fromDyn {g t : Ty Label} {p : Label} {v : Term Label} :
      Ground g → Value v → Compatible g t →
      Step sig labels (.cast t .dyn p (.tagDyn g v)) (.term (.cast t g p v))
  | fromDynBlame {g t : Ty Label} {p : Label} {v : Term Label} :
      Ground g → Value v → ¬ Compatible g t →
      Step sig labels (.cast t .dyn p (.tagDyn g v)) (.blame p)
  | toRefine {s : Ty Label} {b : BaseTy} {p : Label} {pred v : Term Label} :
      Value v → Step sig labels (.cast (.refine b pred) s p v)
        (.term (.app (.lam (.base b) (.test pred p b pred (.var 0))) (.cast (.base b) s p v)))
  | testTrue {b : BaseTy} {p : Label} {pred v : Term Label} :
      Value v →
      Step sig labels (.test (.const (.bool true)) p b pred v) (.term (.tagRefine b pred v))
  | testFalse {b : BaseTy} {p : Label} {pred v : Term Label} :
      Value v → Step sig labels (.test (.const (.bool false)) p b pred v) (.blame p)
  | fromRefine {b : BaseTy} {t : Ty Label} {p : Label} {pred v : Term Label} :
      Value v → Step sig labels (.cast t (.refine b pred) p (.tagRefine b pred v))
        (.term (.cast t (.base b) p v))

/-- Take zero or more term steps, possibly ending with one blame step.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.2 (reflexive and transitive closure of
reduction). -/
inductive Steps (sig : Signature Label) (labels : LabelOps Label) : Term Label → Result Label → Prop
  | refl (t : Term Label) : Steps sig labels t (.term t)
  | next {t u : Term Label} {r : Result Label} :
      Step sig labels t (.term u) → Steps sig labels u r → Steps sig labels t r
  | blame {t : Term Label} {p : Label} :
      Step sig labels t (.blame p) → Steps sig labels t (.blame p)

/-- The compile-time judgment checks source terms; the run-time judgment also checks terms
constructed by reduction.

Source: derived here to distinguish the two typing judgments of P. Wadler and R. B. Findler,
*Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), Figures 3 and 4. -/
inductive Phase where
  | source
  | runtime

/-- Typing. The source rules are shared with run time, and there is no
subsumption. A cast from `s` to `t` requires compatibility and an operand of type `s`.
A dynamic tag requires a value at its ground type. A refinement tag requires a base-typed
value whose instantiated predicate reduces to `true`. A pending test requires a Boolean
condition reachable from the instantiated predicate. The separate well-formedness judgment
checks the closed-predicate convention for the types appearing in source syntax.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §§3.1–3.2 and Figures 3 and 4. -/
inductive HasType (sig : Signature Label) (labels : LabelOps Label) :
    Phase → List (Ty Label) → Term Label → Ty Label → Prop
  | var {phase : Phase} {Γ : List (Ty Label)} {n : Nat} {t : Ty Label} :
      Γ[n]? = some t → HasType sig labels phase Γ (.var n) t
  | const {phase : Phase} {Γ : List (Ty Label)} {c : Constant} {t : Ty Label} :
      sig.typeOf c = some t → HasType sig labels phase Γ (.const c) t
  | lam {phase : Phase} {Γ : List (Ty Label)} {a b : Ty Label} {body : Term Label} :
      HasType sig labels phase (a :: Γ) body b →
      HasType sig labels phase Γ (.lam a body) (.arrow a b)
  | app {phase : Phase} {Γ : List (Ty Label)} {a b : Ty Label} {f arg : Term Label} :
      HasType sig labels phase Γ f (.arrow a b) → HasType sig labels phase Γ arg a →
      HasType sig labels phase Γ (.app f arg) b
  | cast {phase : Phase} {Γ : List (Ty Label)} {s t : Ty Label} {p : Label} {arg : Term Label} :
      HasType sig labels phase Γ arg s → Compatible s t →
      HasType sig labels phase Γ (.cast t s p arg) t
  | tagDyn {Γ : List (Ty Label)} {g : Ty Label} {v : Term Label} :
      Ground g → Value v → HasType sig labels .runtime Γ v g →
      HasType sig labels .runtime Γ (.tagDyn g v) .dyn
  | tagRefine {Γ : List (Ty Label)} {b : BaseTy} {pred v : Term Label} :
      Value v → HasType sig labels .runtime Γ v (.base b) →
      Steps sig labels (pred.instantiate v) (.term (.const (.bool true))) →
      HasType sig labels .runtime Γ (.tagRefine b pred v) (.refine b pred)
  | test {Γ : List (Ty Label)} {b : BaseTy} {p : Label} {cond pred v : Term Label} :
      Value v → HasType sig labels .runtime Γ cond boolTy →
      HasType sig labels .runtime Γ v (.base b) →
      Steps sig labels (pred.instantiate v) (.term cond) →
      HasType sig labels .runtime Γ (.test cond p b pred v) (.refine b pred)

mutual

/-- A type is well formed if every refinement predicate is a well-formed source term and is
Boolean-typed in the single-variable context containing exactly the refinement's base type.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.1 (well-formed types). -/
inductive WellFormedTy (sig : Signature Label) (labels : LabelOps Label) : Ty Label → Prop
  | base (b : BaseTy) : WellFormedTy sig labels (.base b)
  | dyn : WellFormedTy sig labels .dyn
  | arrow {a b : Ty Label} :
      WellFormedTy sig labels a → WellFormedTy sig labels b → WellFormedTy sig labels (.arrow a b)
  | refine {b : BaseTy} {pred : Term Label} :
      WellFormedSource sig labels pred → HasType sig labels .source [.base b] pred boolTy →
      WellFormedTy sig labels (.refine b pred)

/-- The source forms of a term have recursively well-formed type annotations and contain no
run-time-only forms. Typing checks whether each ambient variable is in scope.

Source: derived here from the source syntax and type well-formedness condition of P. Wadler and
R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.1 and Figure 3. -/
inductive WellFormedSource (sig : Signature Label) (labels : LabelOps Label) : Term Label → Prop
  | var (n : Nat) : WellFormedSource sig labels (.var n)
  | const (c : Constant) : WellFormedSource sig labels (.const c)
  | lam {a : Ty Label} {body : Term Label} :
      WellFormedTy sig labels a → WellFormedSource sig labels body →
      WellFormedSource sig labels (.lam a body)
  | app {f arg : Term Label} :
      WellFormedSource sig labels f → WellFormedSource sig labels arg →
      WellFormedSource sig labels (.app f arg)
  | cast {s t : Ty Label} {p : Label} {arg : Term Label} :
      WellFormedTy sig labels s → WellFormedTy sig labels t → WellFormedSource sig labels arg →
      WellFormedSource sig labels (.cast t s p arg)

end

/-- The signature convention of §3: constant types are well formed, and application of a
function constant to a closed, correctly typed value produces a correctly typed term and
cannot allocate blame. These are conditions on signatures, not rules of typing or reduction.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.1 (constant conventions) and §3.2,
reduction rule (1). -/
def Signature.WellFormed (sig : Signature Label) (labels : LabelOps Label) : Prop :=
  (∀ c t, sig.typeOf c = some t → WellFormedTy sig labels t) ∧
    ∀ c a b v, sig.typeOf c = some (.arrow a b) → Value v → HasType sig labels .runtime [] v a →
      (∃ t, sig.apply c v = some t ∧ HasType sig labels .runtime [] t b) ∧
        ∀ p, ¬ Steps sig labels (.app (.const c) v) (.blame p)

/-- Refinement entailment. The cast's source and target must be compatible.
For every label and every pair of closed, correctly typed values `v : s` and `w : t`, if the
cast takes `v` to `w`, the predicate with `w` substituted for its bound variable reduces to
`true`. Failed or diverging casts do not produce such a `w`.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.3 and Figure 5 (entailment). -/
def Entails (sig : Signature Label) (labels : LabelOps Label) (s t : Ty Label)
    (pred : Term Label) : Prop :=
  Compatible s t ∧ ∀ (p : Label) (v w : Term Label), Value v → Value w →
    HasType sig labels .runtime [] v s → HasType sig labels .runtime [] w t →
    Steps sig labels (.cast t s p v) (.term w) →
    Steps sig labels (pred.instantiate w) (.term (.const (.bool true)))

variable (sig : Signature Label) (labels : LabelOps Label)

/-- Ordinary subtyping. The arrow rule is contravariant in the domain and covariant
in the codomain. A left refinement may be dropped; a right refinement requires subtyping to
its base and semantic entailment of its predicate. `Dyn` is a subtype of itself; subtypes of a
ground type may additionally be coerced to `Dyn`.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.3 and Figure 5 (ordinary subtyping). -/
inductive Subtype : Ty Label → Ty Label → Prop
  | base (b : BaseTy) : Subtype (.base b) (.base b)
  | dyn : Subtype .dyn .dyn
  | arrow {a b c d : Ty Label} : Subtype c a → Subtype b d → Subtype (.arrow a b) (.arrow c d)
  | refineLeft {b : BaseTy} {pred : Term Label} {t : Ty Label} :
      Subtype (.base b) t → Subtype (.refine b pred) t
  | refineRight {s : Ty Label} {b : BaseTy} {pred : Term Label} :
      Subtype s (.base b) → Entails sig labels s (.base b) pred → Subtype s (.refine b pred)
  | toDyn {s g : Ty Label} : Ground g → Subtype s g → Subtype s .dyn

mutual

/-- Positive subtyping accepts every type below `Dyn`. Like ordinary subtyping it
forgets left refinements and requires entailment on the right, but its arrow rule asks for
negative subtyping in the reversed domain and positive subtyping in the codomain. The rule
has no compatibility premise.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.3 and Figure 5 (positive subtyping). -/
inductive PosSubtype : Ty Label → Ty Label → Prop
  | base (b : BaseTy) : PosSubtype (.base b) (.base b)
  | toDyn (s : Ty Label) : PosSubtype s .dyn
  | arrow {a b c d : Ty Label} :
      NegSubtype c a → PosSubtype b d → PosSubtype (.arrow a b) (.arrow c d)
  | refineLeft {b : BaseTy} {pred : Term Label} {t : Ty Label} :
      PosSubtype (.base b) t → PosSubtype (.refine b pred) t
  | refineRight {s : Ty Label} {b : BaseTy} {pred : Term Label} :
      PosSubtype s (.base b) → Entails sig labels s (.base b) pred → PosSubtype s (.refine b pred)

/-- Negative subtyping relates `Dyn` to every type. Its arrow rule asks for positive
subtyping in the reversed domain and negative subtyping in the codomain. It compares
refinements by their bases without requiring entailment. A negative subtype of a ground type
is a negative subtype of every type.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.3 and Figure 5 (negative subtyping). -/
inductive NegSubtype : Ty Label → Ty Label → Prop
  | base (b : BaseTy) : NegSubtype (.base b) (.base b)
  | fromDyn (t : Ty Label) : NegSubtype .dyn t
  | arrow {a b c d : Ty Label} :
      PosSubtype c a → NegSubtype b d → NegSubtype (.arrow a b) (.arrow c d)
  | refineLeft {b : BaseTy} {pred : Term Label} {t : Ty Label} :
      NegSubtype (.base b) t → NegSubtype (.refine b pred) t
  | refineRight {s : Ty Label} {b : BaseTy} {pred : Term Label} :
      NegSubtype s (.base b) → NegSubtype s (.refine b pred)
  | ofGround {s g t : Ty Label} : Ground g → NegSubtype s g → NegSubtype s t

end

/-- Naive subtyping is covariant in both positions of an arrow. It relates all types
to `Dyn`, drops left refinements, and admits right refinements with a base-type premise and
semantic entailment.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.3 and Figure 5 (naive subtyping). -/
inductive NaiveSubtype : Ty Label → Ty Label → Prop
  | base (b : BaseTy) : NaiveSubtype (.base b) (.base b)
  | toDyn (s : Ty Label) : NaiveSubtype s .dyn
  | arrow {a b c d : Ty Label} :
      NaiveSubtype a c → NaiveSubtype b d → NaiveSubtype (.arrow a b) (.arrow c d)
  | refineLeft {b : BaseTy} {pred : Term Label} {t : Ty Label} :
      NaiveSubtype (.base b) t → NaiveSubtype (.refine b pred) t
  | refineRight {s : Ty Label} {b : BaseTy} {pred : Term Label} :
      NaiveSubtype s (.base b) → Entails sig labels s (.base b) pred →
      NaiveSubtype s (.refine b pred)

variable {sig labels}

/-- Ordinary subtyping implies compatibility.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.3, Proposition 4 (ordinary subtyping
clause). -/
theorem Subtype.compatible {s t : Ty Label} (h : Subtype sig labels s t) : Compatible s t := by
  induction h with
  | base b => exact .base b
  | dyn => exact .dynLeft _
  | arrow _ _ ih₁ ih₂ => exact .arrow ih₁.symm ih₂
  | refineLeft _ ih => exact .refineLeft ih
  | refineRight _ _ ih => exact .refineRight ih
  | toDyn => exact .dynRight _

/-- Naive subtyping implies compatibility.

Source: P. Wadler and R. B. Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), §3.3, Proposition 4 (naive subtyping
clause). -/
theorem NaiveSubtype.compatible {s t : Ty Label} (h : NaiveSubtype sig labels s t) :
    Compatible s t := by
  induction h with
  | base b => exact .base b
  | toDyn s => exact .dynRight s
  | arrow _ _ ih₁ ih₂ => exact .arrow ih₁ ih₂
  | refineLeft _ ih => exact .refineLeft ih
  | refineRight _ _ ih => exact .refineRight ih

/-- `Int` is a negative subtype of `Bool`, and they are not compatible.

Source: derived here from the compatibility and negative-subtyping rules of P. Wadler and R. B.
Findler, *Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), Figures 3 and 5. -/
theorem NegSubtype.incompatible_example :
    NegSubtype sig labels intTy boolTy ∧ ¬ Compatible (intTy : Ty Label) boolTy := by
  refine ⟨.ofGround (.base .int) (.base .int), ?_⟩
  intro h
  cases h

/-- `Bool → Int` is a positive subtype of `Int → Int`, and the two arrow types are not
compatible.

Source: derived here from the compatibility and subtyping rules of P. Wadler and R. B. Findler,
*Well-Typed Programs Can't Be Blamed*, [ESOP 2009, LNCS
5502](https://doi.org/10.1007/978-3-642-00590-9_1), Figures 3 and 5. -/
theorem PosSubtype.incompatible_example :
    PosSubtype sig labels (.arrow boolTy intTy) (.arrow intTy intTy) ∧
      ¬ Compatible (.arrow (boolTy : Ty Label) intTy) (.arrow intTy intTy) := by
  refine ⟨.arrow (.ofGround (.base .int) (.base .int)) (.base .int), ?_⟩
  intro h
  cases h with
  | arrow hdom _ => cases hdom

end Cslib.Languages.LambdaCalculus.BlameCalculus
