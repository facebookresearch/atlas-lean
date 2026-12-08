/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.PiCalculus.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice.Nat

/-!
# Hierarchical terms of the π-calculus are depth-bounded

D'Osualdo and Ong call a π-calculus term *hierarchical* if its restrictions can be annotated by
the nodes of a fixed finite forest `𝒯` of base types so that every reachable term has a
structurally congruent representative in which nested active restrictions carry strictly
increasing base types. Their Theorem 3 states that every hierarchical term is depth-bounded.
Only the forward implication of Theorem 3 is stated here; the converse, that it fails, is not
stated.

## The calculus

The source uses the monadic π-calculus with guarded choice and guarded replication:
`P ::= 0 | νx.P | P ∥ P | M | !M`, `M ::= M + M | π.P` and `π ::= a(x) | ā⟨b⟩ | τ`. The existing
`Cslib.PiCalculus.Proc` has no `τ` prefix, allows sums and replications of arbitrary processes
and has unlabelled restrictions, so it is not used here. This file gives the source's grammar
with each restriction carrying a label from a type `T` (`Proc T`, `Choice T`). Plain terms are
`Term := Proc Unit`, and `Proc.erase` forgets the labels. Names reuse the de Bruijn names of
`Cslib.PiCalculus`: `Name.var i` refers to the `i`-th enclosing binder (an input or a
restriction), and `liftName`, `substName` and `swapNameAt` act on names under binders. This
makes α-conversion syntactic identity.

`Cong` is structural congruence (Definition 1). The source makes `0` the neutral element of both
`+` and `∥`. To express this for `+`, choices include the empty choice `Choice.nil`, which is
`0` written as a summand: `ChoiceCong.sum_nil` makes it neutral for `+`, and `Cong.choice_nil`
identifies it, as a process, with `0`. Annotations are invariant under α-conversion and
replication unfolding. `Reduces` is reduction up to structural congruence (Definition 2): two
parallel choices offering matching output and input branches communicate, and a standalone
`τ.P` steps to `P`. As in the source, a `τ` prefix fires only as a whole parallel component, not
as one branch of a larger sum. In a step, the continuation of each fired prefix becomes active.
The labels of its active restrictions may be chosen afresh (`Reannot`), and every other label is
kept. These are the restrictions *activated* by the step (Definition 2 and the annotated
transition relation of Section 3). For plain terms, `Unit` labels make re-annotation trivial, so
`Reduces` is the reduction relation of Definition 2.

## Depth and hierarchy

`Proc.nestNu` is the nesting of restrictions, `Term.depth` is its least value over a congruence
class, and `DepthBounded` is Definition 4. A finite forest of base types is a finite type with an
acyclic parent map (`Hierarchy`), and `Hierarchy.Lt` is its strict ancestor order.
`Proc.IncreasingFrom` says that along every path of the forest representation the labels of
nested active restrictions strictly increase. `TCompatible` asks for this of some congruent
representative (Definition 6). Requiring it on every path, rather than only on paths that end in a
sequential leaf, gives the same notion: restrictions with no sequential process below them are
removed up to congruence by `ν(x : t).0 ≡ 0`.

A `ConsistentAnnotation` is the choice function of Section 3. It lifts every reduction of the
erasure of an annotated term to an annotated reduction with that erasure. `Hierarchical` is
Definition 7: some finite forest, some annotation of the term and some consistent annotation make
every annotated term reachable in the lifted transition system `𝒯`-compatible.

This module holds the annotated π-calculus (`Prefix`, `Proc`, `Choice` with renaming,
relabeling, erasure, lifting, substitution and swapping), structural congruence (`Cong`,
`ChoiceCong`), branch selection (`Choice.Offers`), re-annotation (`Reannot`), reduction
(`Reduces`), restriction nesting (`Proc.nestNu`), depth (`Term.depth`), depth-bounded terms
(`DepthBounded`), forests of base types (`Hierarchy`, `Hierarchy.Lt`), increasing nested
restrictions (`Proc.IncreasingFrom`), `𝒯`-compatibility (`TCompatible`), consistent annotations
(`ConsistentAnnotation`, `ConsistentAnnotation.Step`) and hierarchical terms (`Hierarchical`),
and proves `Hierarchical.depthBounded`: a hierarchical term is depth-bounded. The bound is the
number of base types. Each plain reduction sequence lifts along the consistent annotation to an
annotated one with the same erasure; a `𝒯`-compatible representative has nesting at most the
number of base types, since nested restrictions strictly increase along a finite forest; and
depth is the least nesting over the congruence class, whose erasure is congruent to the plain
term because erasure preserves congruence.

## References

- Emanuele D'Osualdo and C.-H. Luke Ong, *On Hierarchical Communication Topologies in the
  π-calculus*, ESOP 2016, LNCS 9632, Springer, 2016, pp. 149–175,
  doi:10.1007/978-3-662-49498-1_7 (arXiv:1601.01725v2): Definitions 1–4 (Section 2),
  Definitions 5–7 and Theorem 3 (Section 3).
- Roland Meyer, *On boundedness in depth in the π-calculus*, IFIP TCS 2008, for depth-bounded
  terms.
-/

@[expose] public section

namespace Cslib.PiCalculus.Annotated

open Relation

universe u v

/-- **Prefixes.** An input `a(x)`, which binds the de Bruijn variable `0` in its continuation, an
output `ā⟨b⟩` of the name `b` on the channel `a`, or the silent prefix `τ`. -/
inductive Prefix where
  | inp (a : Name) : Prefix
  | out (a b : Name) : Prefix
  | tau : Prefix
  deriving DecidableEq, Repr

mutual

/-- **Annotated π-terms.** The terms `0`, `ν(x : t).P`, `P ∥ Q`, a choice `M` and a guarded
replication `!M`, where each restriction carries a label `t : T`. The restriction binds the de
Bruijn variable `0` in its scope. Plain terms take `T = Unit`. -/
inductive Proc (T : Type u) : Type u where
  | nil : Proc T
  | nu (t : T) (P : Proc T) : Proc T
  | par (P Q : Proc T) : Proc T
  | choice (M : Choice T) : Proc T
  | repl (M : Choice T) : Proc T

/-- **Guarded choices.** `M ::= 0 | M + M | π.P`. The empty choice `0` is the source's neutral
element `0` of `+`, written as a summand (neutral by `ChoiceCong.sum_nil`); it is congruent to
the process `0` (`Cong.choice_nil`). -/
inductive Choice (T : Type u) : Type u where
  | nil : Choice T
  | prefix (π : Prefix) (P : Proc T) : Choice T
  | sum (M N : Choice T) : Choice T

end

/-- The number of variables a prefix binds in its continuation. -/
def Prefix.binders : Prefix → ℕ
  | .inp _ => 1
  | .out _ _ => 0
  | .tau => 0

/-- Apply `f k` to the names of a prefix that lies under `k` binders. -/
def Prefix.rename (f : ℕ → Name → Name) (k : ℕ) : Prefix → Prefix
  | .inp a => .inp (f k a)
  | .out a b => .out (f k a) (f k b)
  | .tau => .tau

mutual

/-- Apply `f k` to every name occurrence under `k` enclosing binders, counting the binders
already crossed from the start value. Labels are unchanged. -/
def Proc.rename {T : Type u} (f : ℕ → Name → Name) (k : ℕ) : Proc T → Proc T
  | .nil => .nil
  | .nu t P => .nu t (Proc.rename f (k + 1) P)
  | .par P Q => .par (Proc.rename f k P) (Proc.rename f k Q)
  | .choice M => .choice (Choice.rename f k M)
  | .repl M => .repl (Choice.rename f k M)

/-- Apply `f k` to every name occurrence of a choice under `k` enclosing binders. -/
def Choice.rename {T : Type u} (f : ℕ → Name → Name) (k : ℕ) : Choice T → Choice T
  | .nil => .nil
  | .prefix π P => .prefix (π.rename f k) (Proc.rename f (k + π.binders) P)
  | .sum M N => .sum (Choice.rename f k M) (Choice.rename f k N)

end

mutual

/-- Change every label by `g`, keeping the names. -/
def Proc.relabel {T : Type u} {U : Type v} (g : T → U) : Proc T → Proc U
  | .nil => .nil
  | .nu t P => .nu (g t) (Proc.relabel g P)
  | .par P Q => .par (Proc.relabel g P) (Proc.relabel g Q)
  | .choice M => .choice (Choice.relabel g M)
  | .repl M => .repl (Choice.relabel g M)

/-- Change every label of a choice by `g`, keeping the names. -/
def Choice.relabel {T : Type u} {U : Type v} (g : T → U) : Choice T → Choice U
  | .nil => .nil
  | .prefix π P => .prefix π (Proc.relabel g P)
  | .sum M N => .sum (Choice.relabel g M) (Choice.relabel g N)

end

/-- **Plain π-terms**, whose restrictions carry no information. -/
abbrev Term : Type := Proc Unit

/-- **Type erasure.** Forget the annotation of every restriction. -/
def Proc.erase {T : Type u} (P : Proc T) : Term := P.relabel fun _ => ()

/-- Shift the free variables at or above `c` up by one, as when a term is moved under a new
binder. -/
def Proc.lift {T : Type u} (c : ℕ) : Proc T → Proc T :=
  Proc.rename (fun k => liftName (c + k)) 0

/-- Substitute the name `b` for the innermost free variable, lowering the other free variables by
one. Under binders, `b` is lifted so that it keeps naming the same channel. -/
def Proc.subst {T : Type u} (P : Proc T) (b : Name) : Proc T :=
  Proc.rename (fun k => substName ((liftName 0)^[k] b) k) 0 P

/-- Swap the two innermost free variables, as when two adjacent restrictions trade places. -/
def Proc.swap {T : Type u} : Proc T → Proc T :=
  Proc.rename (fun k => swapNameAt k) 0

mutual

/-- **Structural congruence** (D'Osualdo and Ong, Definition 1). It is the least congruence
under which `∥` is associative and commutative with neutral element `0`, `+` is associative and
commutative with neutral element `0` (the empty choice, congruent to the process `0`),
`ν(x : t).0 ≡ 0`, adjacent restrictions commute (`ν a.ν b.P ≡ ν b.ν a.P`), replication unfolds
(`!M ≡ M ∥ !M`), and scope extrudes (`P ∥ ν a.Q ≡ ν a.(P ∥ Q)` when `a ∉ fn(P)`, which in de
Bruijn form lifts `P`). Labels move with their restrictions, and α-conversion is syntactic. -/
inductive Cong {T : Type u} : Proc T → Proc T → Prop where
  | refl (P : Proc T) : Cong P P
  | symm {P Q : Proc T} : Cong P Q → Cong Q P
  | trans {P Q R : Proc T} : Cong P Q → Cong Q R → Cong P R
  | par_comm (P Q : Proc T) : Cong (.par P Q) (.par Q P)
  | par_assoc (P Q R : Proc T) : Cong (.par (.par P Q) R) (.par P (.par Q R))
  | par_nil (P : Proc T) : Cong (.par P .nil) P
  | choice_nil : Cong (.choice .nil) .nil
  | nu_nil (t : T) : Cong (.nu t .nil) .nil
  | nu_swap (s t : T) (P : Proc T) : Cong (.nu s (.nu t P)) (.nu t (.nu s P.swap))
  | repl_unfold (M : Choice T) : Cong (.repl M) (.par (.choice M) (.repl M))
  | scope (t : T) (P Q : Proc T) : Cong (.par P (.nu t Q)) (.nu t (.par (P.lift 0) Q))
  | nu_cong (t : T) {P P' : Proc T} : Cong P P' → Cong (.nu t P) (.nu t P')
  | par_cong {P P' Q Q' : Proc T} : Cong P P' → Cong Q Q' → Cong (.par P Q) (.par P' Q')
  | choice_cong {M M' : Choice T} : ChoiceCong M M' → Cong (.choice M) (.choice M')
  | repl_cong {M M' : Choice T} : ChoiceCong M M' → Cong (.repl M) (.repl M')

/-- **Structural congruence of choices.** `+` is associative and commutative with the empty
choice `0` as neutral element, and congruence applies inside sums and continuations. -/
inductive ChoiceCong {T : Type u} : Choice T → Choice T → Prop where
  | refl (M : Choice T) : ChoiceCong M M
  | symm {M N : Choice T} : ChoiceCong M N → ChoiceCong N M
  | trans {M N L : Choice T} : ChoiceCong M N → ChoiceCong N L → ChoiceCong M L
  | sum_comm (M N : Choice T) : ChoiceCong (.sum M N) (.sum N M)
  | sum_assoc (M N L : Choice T) : ChoiceCong (.sum (.sum M N) L) (.sum M (.sum N L))
  | sum_nil (M : Choice T) : ChoiceCong (.sum M .nil) M
  | sum_cong {M M' N N' : Choice T} : ChoiceCong M M' → ChoiceCong N N' →
      ChoiceCong (.sum M N) (.sum M' N')
  | prefix_cong (π : Prefix) {P P' : Proc T} : Cong P P' →
      ChoiceCong (.prefix π P) (.prefix π P')

end

/-- **Branch selection.** The choice `M` offers the branch `π.P`. The empty choice offers
nothing. -/
inductive Choice.Offers {T : Type u} : Choice T → Prefix → Proc T → Prop where
  | prefix (π : Prefix) (P : Proc T) : Choice.Offers (.prefix π P) π P
  | left {M : Choice T} {π : Prefix} {P : Proc T} (N : Choice T) :
      Choice.Offers M π P → Choice.Offers (.sum M N) π P
  | right {N : Choice T} {π : Prefix} {P : Proc T} (M : Choice T) :
      Choice.Offers N π P → Choice.Offers (.sum M N) π P

/-- **Re-annotation of active restrictions.** `Reannot P P'` holds when `P'` is `P` with the
labels of its active restrictions, those not under a prefix or a replication, chosen afresh.
All other labels and all names are kept. -/
inductive Reannot {T : Type u} : Proc T → Proc T → Prop where
  | nil : Reannot .nil .nil
  | nu (s t : T) {P P' : Proc T} : Reannot P P' → Reannot (.nu s P) (.nu t P')
  | par {P P' Q Q' : Proc T} : Reannot P P' → Reannot Q Q' → Reannot (.par P Q) (.par P' Q')
  | choice (M : Choice T) : Reannot (.choice M) (.choice M)
  | repl (M : Choice T) : Reannot (.repl M) (.repl M)

/-- **Reduction** (D'Osualdo and Ong, Definition 2, and its annotated version in Section 3). Two
parallel choices offering `ā⟨b⟩.P` and `a(x).Q` (each possibly among other summands)
communicate to `P ∥ Q[b/x]`. A standalone `τ.P`, with no other summands, steps to `P`, as in the
source's case `νW.(τ.νY.P' ∥ C) → νWY.(P' ∥ C)` (congruent to `νW.(νY.P' ∥ C)` by scope
extrusion). Reduction is closed under `∥`, under
restriction and under structural congruence. The restrictions activated by a step are the active
restrictions of the fired continuations, and their labels may be chosen afresh. Every other label
is kept. -/
inductive Reduces {T : Type u} : Proc T → Proc T → Prop where
  | comm {M N : Choice T} {a b : Name} {P Q P' Q' : Proc T} :
      M.Offers (.out a b) P → N.Offers (.inp a) Q → Reannot P P' → Reannot Q Q' →
      Reduces (.par (.choice M) (.choice N)) (.par P' (Q'.subst b))
  | tau {P P' : Proc T} : Reannot P P' → Reduces (.choice (.prefix .tau P)) P'
  | par {P P' : Proc T} (Q : Proc T) : Reduces P P' → Reduces (.par P Q) (.par P' Q)
  | nu (t : T) {P P' : Proc T} : Reduces P P' → Reduces (.nu t P) (.nu t P')
  | cong {P P' Q Q' : Proc T} : Cong P P' → Reduces P' Q' → Cong Q' Q → Reduces P Q

/-- **Nesting of restrictions.** `nest_ν(0) = nest_ν(M) = nest_ν(!M) = 0`,
`nest_ν(ν x.P) = 1 + nest_ν(P)` and `nest_ν(P ∥ Q) = max (nest_ν(P)) (nest_ν(Q))`. -/
def Proc.nestNu {T : Type u} : Proc T → ℕ
  | .nil => 0
  | .nu _ P => P.nestNu + 1
  | .par P Q => max P.nestNu Q.nestNu
  | .choice _ => 0
  | .repl _ => 0

/-- **Depth.** The least nesting of restrictions among the terms structurally congruent to `Q`,
`depth(Q) = min {nest_ν(Q') | Q' ≡ Q}`. -/
noncomputable def Term.depth (Q : Term) : ℕ :=
  sInf {n | ∃ Q' : Term, Cong Q Q' ∧ Q'.nestNu = n}

/-- **Depth-bounded terms** (D'Osualdo and Ong, Definition 4, after Meyer). Some `k` bounds the
depth of every term reachable from `P`. -/
def DepthBounded (P : Term) : Prop :=
  ∃ k : ℕ, ∀ Q : Term, ReflTransGen Reduces P Q → Q.depth ≤ k

/-- **A forest of base types.** Each base type has at most one parent, and following parents
never returns to the start. On a finite type this is a finite forest `(𝒯, ≺)`. -/
structure Hierarchy (T : Type u) where
  /-- The parent of a base type, or `none` for a root. -/
  parent : T → Option T
  /-- The parent relation has no cycles. -/
  acyclic : ∀ t, ¬ TransGen (fun s t => parent t = some s) t t

/-- The strict ancestor order `<` of a forest of base types: `s < t` when `s` lies strictly above
`t`. -/
def Hierarchy.Lt {T : Type u} (H : Hierarchy T) (s t : T) : Prop :=
  TransGen (fun s t => H.parent t = some s) s t

/-- **Increasing nested restrictions.** Along every path of the forest representation of `P`,
the labels of nested active restrictions strictly increase for `lt`, and each one is
`lt`-greater than the optional label `b` of the enclosing active restriction. -/
def Proc.IncreasingFrom {T : Type u} (lt : T → T → Prop) : Option T → Proc T → Prop
  | _, .nil => True
  | b, .nu t P => (∀ s ∈ b, lt s t) ∧ P.IncreasingFrom lt (some t)
  | b, .par P Q => P.IncreasingFrom lt b ∧ Q.IncreasingFrom lt b
  | _, .choice _ => True
  | _, .repl _ => True

/-- **`𝒯`-compatibility.** Some term congruent to `P` has strictly increasing labels
`t₁ < t₂ < ⋯ < tₖ` along every path of nested active restrictions of its forest representation.
D'Osualdo and Ong's Definition 6 asks this of the traces `(x₁, t₁) ⋯ (xₖ, tₖ) A` that end in a
sequential process. -/
def TCompatible {T : Type u} (H : Hierarchy T) (P : Proc T) : Prop :=
  ∃ P' : Proc T, Cong P P' ∧ P'.IncreasingFrom H.Lt none

/-- **Consistent annotations** (D'Osualdo and Ong, Section 3). A choice function that, given an
annotation `A` of a term and a reduction of its erasure to `Q`, returns an annotation of `Q` to
which `A` reduces. Active restrictions keep their labels, and newly activated restrictions get
some label. -/
structure ConsistentAnnotation (T : Type u) where
  /-- The annotated target chosen for a reduction of the erasure. -/
  next : (A : Proc T) → (Q : Term) → Reduces A.erase Q → Proc T
  /-- The chosen target is an annotation of the plain target. -/
  erase_next : ∀ A Q h, (next A Q h).erase = Q
  /-- The annotated term reduces to the chosen target. -/
  reduces_next : ∀ A Q h, Reduces A (next A Q h)

/-- The transition relation of the annotated system lifted along a consistent annotation. -/
def ConsistentAnnotation.Step {T : Type u} (c : ConsistentAnnotation T) (A B : Proc T) : Prop :=
  ∃ (Q : Term) (h : Reduces A.erase Q), B = c.next A Q h

/-- **Hierarchical terms** (D'Osualdo and Ong, Definition 7). There are a finite forest `𝒯` of
base types, an annotation `A₀` of `P` and a consistent annotation of the semantics such that every
annotated term reachable from `A₀` is `𝒯`-compatible. -/
def Hierarchical (P : Term) : Prop :=
  ∃ (T : Type) (_ : Finite T) (H : Hierarchy T) (A₀ : Proc T) (c : ConsistentAnnotation T),
    A₀.erase = P ∧ ∀ B, ReflTransGen c.Step A₀ B → TCompatible H B

mutual
/-- **Renaming commutes with relabeling** on terms: renaming acts only on names, relabeling
only on labels. -/
private theorem Proc.rename_relabel {T : Type u} {U : Type v} (g : T → U)
    (f : ℕ → Name → Name) (k : ℕ) (P : Proc T) :
    (P.rename f k).relabel g = (P.relabel g).rename f k := by
  match P with
  | .nil => rfl
  | .nu t P => simp [Proc.rename, Proc.relabel, Proc.rename_relabel g f (k + 1) P]
  | .par P Q => simp [Proc.rename, Proc.relabel, Proc.rename_relabel g f k P,
      Proc.rename_relabel g f k Q]
  | .choice M => simp [Proc.rename, Proc.relabel, Choice.rename_relabel g f k M]
  | .repl M => simp [Proc.rename, Proc.relabel, Choice.rename_relabel g f k M]
/-- **Renaming commutes with relabeling** on choices. -/
private theorem Choice.rename_relabel {T : Type u} {U : Type v} (g : T → U)
    (f : ℕ → Name → Name) (k : ℕ) (M : Choice T) :
    (M.rename f k).relabel g = (M.relabel g).rename f k := by
  match M with
  | .nil => rfl
  | .prefix π P => simp [Choice.rename, Choice.relabel,
      Proc.rename_relabel g f (k + π.binders) P]
  | .sum M N => simp [Choice.rename, Choice.relabel, Choice.rename_relabel g f k M,
      Choice.rename_relabel g f k N]
end

/-- **Erasure commutes with swapping** the two innermost free variables. -/
private theorem erase_swap {T : Type u} (P : Proc T) : (P.swap).erase = (P.erase).swap := by
  simp [Proc.erase, Proc.swap, Proc.rename_relabel]
/-- **Erasure commutes with lifting** free variables under a new binder. -/
private theorem erase_lift {T : Type u} (c : ℕ) (P : Proc T) :
    (P.lift c).erase = (P.erase).lift c := by
  simp [Proc.erase, Proc.lift, Proc.rename_relabel]
mutual
/-- **Erasure preserves structural congruence** of terms: congruent annotated terms erase to
congruent plain terms. -/
private theorem Cong.erase_of_cong {T : Type u} {P Q : Proc T} (h : Cong P Q) :
    Cong P.erase Q.erase := by
  match h with
  | .refl P => exact Cong.refl _
  | .symm h1 => exact Cong.symm (Cong.erase_of_cong h1)
  | .trans h1 h2 => exact Cong.trans (Cong.erase_of_cong h1) (Cong.erase_of_cong h2)
  | .par_comm P Q => exact Cong.par_comm _ _
  | .par_assoc P Q R => exact Cong.par_assoc _ _ _
  | .par_nil P => exact Cong.par_nil _
  | .choice_nil => exact Cong.choice_nil
  | .nu_nil t => exact Cong.nu_nil ()
  | .nu_swap s t P =>
    change Cong (.nu () (.nu () P.erase)) (.nu () (.nu () (P.swap).erase))
    rw [erase_swap]
    exact Cong.nu_swap () () _
  | .repl_unfold M => exact Cong.repl_unfold _
  | .scope t P Q =>
    change Cong (.par P.erase (.nu () Q.erase)) (.nu () (.par ((P.lift 0).erase) Q.erase))
    rw [erase_lift]
    exact Cong.scope () _ _
  | .nu_cong t h1 => exact Cong.nu_cong () (Cong.erase_of_cong h1)
  | .par_cong h1 h2 => exact Cong.par_cong (Cong.erase_of_cong h1) (Cong.erase_of_cong h2)
  | .choice_cong h1 => exact Cong.choice_cong (ChoiceCong.erase_of_choiceCong h1)
  | .repl_cong h1 => exact Cong.repl_cong (ChoiceCong.erase_of_choiceCong h1)
/-- **Erasure preserves structural congruence** of choices. -/
private theorem ChoiceCong.erase_of_choiceCong {T : Type u} {M N : Choice T}
    (h : ChoiceCong M N) :
    ChoiceCong (M.relabel fun _ => ()) (N.relabel fun _ => ()) := by
  match h with
  | .refl M => exact ChoiceCong.refl _
  | .symm h1 => exact ChoiceCong.symm (ChoiceCong.erase_of_choiceCong h1)
  | .trans h1 h2 =>
    exact ChoiceCong.trans (ChoiceCong.erase_of_choiceCong h1) (ChoiceCong.erase_of_choiceCong h2)
  | .sum_comm M N => exact ChoiceCong.sum_comm _ _
  | .sum_assoc M N L => exact ChoiceCong.sum_assoc _ _ _
  | .sum_nil M => exact ChoiceCong.sum_nil _
  | .sum_cong h1 h2 =>
    exact ChoiceCong.sum_cong (ChoiceCong.erase_of_choiceCong h1)
      (ChoiceCong.erase_of_choiceCong h2)
  | .prefix_cong π h1 => exact ChoiceCong.prefix_cong π (Cong.erase_of_cong h1)
end

/-- **Erasure preserves restriction nesting**: labels do not affect `nestNu`. -/
private theorem Proc.nestNu_erase {T : Type u} (P : Proc T) : P.erase.nestNu = P.nestNu := by
  match P with
  | .nil => rfl
  | .nu t P => simpa [Proc.erase, Proc.relabel, Proc.nestNu] using Proc.nestNu_erase P
  | .par P Q =>
    simpa [Proc.erase, Proc.relabel, Proc.nestNu] using
      congr (congrArg max (Proc.nestNu_erase P)) (Proc.nestNu_erase Q)
  | .choice M => rfl
  | .repl M => rfl
open scoped Classical in
/-- **One restriction uses one label.** The base types strictly below `t` inject into those
strictly below `b`: every type below `t` is below `b` by transitivity, and `t` itself is missed
by acyclicity, so there are strictly fewer of them. -/
private theorem card_above_lt {T : Type u} [Fintype T] (H : Hierarchy T) (b : Option T) (t : T)
    (hbt : ∀ s ∈ b, H.Lt s t) :
    Fintype.card { t' : T // ∀ s ∈ (some t : Option T), H.Lt s t' } <
      Fintype.card { t' : T // ∀ s ∈ b, H.Lt s t' } := by
  let f : { t' : T // ∀ s ∈ (some t : Option T), H.Lt s t' } →
      { t' : T // ∀ s ∈ b, H.Lt s t' } :=
    fun x => ⟨x.val, fun s hs => TransGen.trans (hbt s hs) (x.property t (Option.mem_def.mpr rfl))⟩
  refine Fintype.card_lt_of_injective_not_surjective f ?_ ?_
  · intro x y hxy
    have h1 := congrArg Subtype.val hxy
    have h2 : x.val = y.val := h1
    exact Subtype.ext h2
  · intro hsurj
    obtain ⟨x, hx⟩ := hsurj ⟨t, hbt⟩
    have h1 := congrArg Subtype.val hx
    have hval : x.val = t := h1
    have hlt : H.Lt t x.val := x.property t (Option.mem_def.mpr rfl)
    rw [hval] at hlt
    exact H.acyclic t hlt
open scoped Classical in
/-- **Increasing restrictions fit in the forest.** If nested active restrictions strictly increase
below `b`, the nesting is at most the number of base types strictly below `b`. -/
private theorem nestNu_le_card_aux {T : Type u} [Fintype T] (H : Hierarchy T) (b : Option T)
    (P : Proc T) (h : P.IncreasingFrom H.Lt b) :
    P.nestNu ≤ Fintype.card { t : T // ∀ s ∈ b, H.Lt s t } := by
  match P with
  | .nil => exact Nat.zero_le _
  | .nu t P =>
    simp only [Proc.nestNu, Proc.IncreasingFrom] at h ⊢
    obtain ⟨hbt, hP⟩ := h
    have ih := nestNu_le_card_aux H (some t) P hP
    have hlt := card_above_lt H b t hbt
    omega
  | .par P Q =>
    simp only [Proc.nestNu, Proc.IncreasingFrom] at h ⊢
    obtain ⟨hP, hQ⟩ := h
    have ihP := nestNu_le_card_aux H b P hP
    have ihQ := nestNu_le_card_aux H b Q hQ
    exact max_le_iff.mpr ⟨ihP, ihQ⟩
  | .choice M => exact Nat.zero_le _
  | .repl M => exact Nat.zero_le _
open scoped Classical in
/-- **Increasing restrictions fit in the forest.** A term whose nested active restrictions
strictly increase has nesting at most the number of base types. -/
private theorem nestNu_le_card {T : Type u} [Fintype T] (H : Hierarchy T) (P : Proc T)
    (h : P.IncreasingFrom H.Lt none) : P.nestNu ≤ Fintype.card T := by
  have haux := nestNu_le_card_aux H none P h
  have heq : Fintype.card { t : T // ∀ s ∈ (none : Option T), H.Lt s t } = Fintype.card T :=
    Fintype.card_congr
      { toFun := Subtype.val
        invFun := fun t => ⟨t, fun s hs => absurd hs (Option.not_mem_none s)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq] at haux
  exact haux

/-- **Lifting plain reductions.** Every reduction sequence of the erasure of `A` lifts along the
consistent annotation `c` to an annotated reduction sequence from `A` whose erasure is the plain
target, by following `c.next` step by step. -/
private theorem liftReduces {T : Type u} (c : ConsistentAnnotation T) {A : Proc T} {R Q : Term}
    (hA : A.erase = R) (h : ReflTransGen Reduces R Q) :
    ∃ B, ReflTransGen c.Step A B ∧ B.erase = Q := by
  induction h generalizing A with
  | refl => exact ⟨A, ReflTransGen.refl, hA⟩
  | tail _ hMQ ih =>
    obtain ⟨B, hAB, rfl⟩ := ih hA
    exact ⟨c.next B _ hMQ, hAB.tail ⟨_, hMQ, rfl⟩, c.erase_next B _ hMQ⟩

/-- **Hierarchical terms are depth-bounded.** If a π-term `P` is hierarchical (some annotation
of its restrictions by a finite forest of base types, extended consistently along reductions,
keeps every reachable term `𝒯`-compatible), then `P` is depth-bounded: some `k` bounds the
depth of every term reachable from `P` (D'Osualdo and Ong, *On Hierarchical Communication
Topologies in the π-calculus*, ESOP 2016, Theorem 3, the forward implication). -/
public theorem Hierarchical.depthBounded {P : Term} (h : Hierarchical P) : DepthBounded P
    := by
  obtain ⟨T, hfin, H, A₀, c, rfl, hcomp⟩ := h
  have : Fintype T := @Fintype.ofFinite T hfin
  refine ⟨Fintype.card T, fun Q hPQ => ?_⟩
  obtain ⟨B, hAB, rfl⟩ := liftReduces c rfl hPQ
  obtain ⟨P', hcong, hincr⟩ := hcomp B hAB
  have hmem : P'.erase.nestNu ∈ { n : ℕ | ∃ Q' : Term, Cong B.erase Q' ∧ Q'.nestNu = n } :=
    ⟨P'.erase, Cong.erase_of_cong hcong, rfl⟩
  have hdepth : (B.erase).depth ≤ P'.erase.nestNu := Nat.sInf_le hmem
  calc (B.erase).depth ≤ P'.erase.nestNu := hdepth
    _ = P'.nestNu := P'.nestNu_erase
    _ ≤ Fintype.card T := nestNu_le_card H P' hincr

end Cslib.PiCalculus.Annotated
