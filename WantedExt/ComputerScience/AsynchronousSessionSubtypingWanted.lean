/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Asynchronous subtyping of binary session types

Binary session types built from labeled output selection, input branching and
recursion, with `n`-unfolding, input contexts with numbered holes, and the
asynchronous subtyping relation: a subtype may anticipate an output that the
supertype performs only after some inputs, since outputs are buffered. It is
the largest relation satisfying four simulation clauses (termination,
output anticipation through a well-formed input context, input branching
contravariance, and recursion unfolding).

## References

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, *Undecidability of
  asynchronous session subtyping*, Information and Computation 256, 300–320,
  2017, https://doi.org/10.1016/j.ic.2017.07.010; read as arXiv:1611.05026v3,
  https://arxiv.org/abs/1611.05026v3: Definitions 2.1 (session types),
  2.2 (`n`-unfolding), 2.3 (input context) and 2.4 (asynchronous subtyping).
-/

@[expose] public section

namespace Cslib.AsyncSubtyping

universe u

/-- **Binary session types.** Over a set `L` of labels: output selection,
input branching, recursion, recursion variable and termination. A `Finset`
models the finite set of labels of a selection or branching, so labels are
pairwise distinct by construction. Recursion variables are de Bruijn indices
(`Nat`), with `mu` binding index `0`. -/
inductive SessionType (L : Type u) : Type u
  | end : SessionType L
  | var : Nat → SessionType L
  | mu : SessionType L → SessionType L
  | select : (s : Finset L) → (s → SessionType L) → SessionType L
  | branch : (s : Finset L) → (s → SessionType L) → SessionType L

/-- **Input contexts.** A session type with holes: either hole `n` or an input
branching over input contexts. Only branchings appear; there are no selections,
recursions, variables or `end`. -/
inductive InputContext (L : Type u) : Type u
  | hole : Nat → InputContext L
  | branch : (s : Finset L) → (s → InputContext L) → InputContext L

/-- Lift free de Bruijn indices at or above `c` by `k`. -/
def lift {L : Type u} : SessionType L → Nat → Nat → SessionType L
  | .end, _, _ => .end
  | .var n, k, c => .var (if n < c then n else n + k)
  | .mu T, k, c => .mu (lift T k (c + 1))
  | .select s cont, k, c => .select s (fun i => lift (cont i) k c)
  | .branch s cont, k, c => .branch s (fun i => lift (cont i) k c)

/-- Substitute `S` for de Bruijn index `k`, removing one binder level. -/
def subst {L : Type u} : SessionType L → Nat → SessionType L → SessionType L
  | .end, _, _ => .end
  | .var n, k, S =>
      if _ : n < k then .var n else if _ : n = k then S else .var (n - 1)
  | .mu T, k, S => .mu (subst T (k + 1) (lift S 1 0))
  | .select s cont, k, S => .select s (fun i => subst (cont i) k S)
  | .branch s cont, k, S => .branch s (fun i => subst (cont i) k S)

/-- **One-step unfolding.** Replaces `mu T` by `T{mu T / 0}` and acts
componentwise on selections and branchings, leaving variables and `end`
unchanged. -/
def unfoldOnce {L : Type u} : SessionType L → SessionType L
  | .end => .end
  | .var n => .var n
  | .mu T => subst T 0 (.mu T)
  | .select s cont => .select s (fun i => unfoldOnce (cont i))
  | .branch s cont => .branch s (fun i => unfoldOnce (cont i))

/-- **`n`-unfolding.** `unfold 0 T = T` and
`unfold (n+1) T = unfoldOnce (unfold n T)`. -/
def unfold {L : Type u} (n : Nat) (T : SessionType L) : SessionType L :=
  match n with
  | 0 => T
  | k + 1 => unfoldOnce (unfold k T)

/-- Collect the hole indices occurring in an input context. -/
noncomputable def holesList {L : Type u} : InputContext L → List Nat
  | .hole n => [n]
  | .branch s cont =>
      ((s.attach.toList.map (fun i => holesList (cont i))).flatten)

/-- **Well-formed input contexts.** `WellFormed A m` holds when `1 ≤ m` and `A`
contains exactly one hole `k` for each `k ≤ m`: the hole list has no duplicates
and its finset is `Finset.Icc 1 m`. -/
def WellFormed {L : Type u} (A : InputContext L) (m : Nat) : Prop :=
  1 ≤ m ∧ (holesList A).Nodup ∧ (holesList A).toFinset = Finset.Icc 1 m

/-- **Filling holes.** `fill A F` replaces each hole `n` in `A` by `F n`. For a
well-formed `A` with holes `1, …, m`, only `F 1, …, F m` matter. -/
def fill {L : Type u} : InputContext L → (Nat → SessionType L) → SessionType L
  | .hole n, F => F n
  | .branch s cont, F => .branch s (fun i => fill (cont i) F)

/-- **Subtyping relations.** `R` is a subtyping relation when every `(T, S)` in
`R` satisfies the four simulation clauses: (1) if `T = end` then some unfolding
of `S` is `end`; (2) if `T` is a selection over `I` then some unfolding of `S`
is a well-formed input context filled with selections over `J k ⊇ I`, with
continuations related through the same context; (3) if `T` is a branching over
`I` then some unfolding of `S` is a branching over `J ⊆ I` with related
continuations; (4) if `T = mu T'` then `(T'{T / 0}, S)` is in `R`. Free
variables impose no constraint, since no clause matches them. -/
def IsSubtypingRelation {L : Type u}
    (R : SessionType L → SessionType L → Prop) : Prop :=
  ∀ T S, R T S →
    (T = .end → ∃ n : Nat, unfold n S = .end) ∧
    (∀ (I : Finset L) (Tc : I → SessionType L),
      T = .select I Tc →
      ∃ (n : Nat) (A : InputContext L) (m : Nat),
        WellFormed A m ∧
        ∃ (J : Nat → Finset L) (Sc : ∀ k, J k → SessionType L)
          (hSub : ∀ k ∈ Finset.Icc 1 m, I ⊆ J k),
          unfold n S = fill A (fun k => .select (J k) (Sc k)) ∧
          ∀ i : I, R (Tc i) (fill A (fun k =>
            if hk : k ∈ Finset.Icc 1 m then
              Sc k ⟨i.val, (hSub k hk) i.property⟩
            else .end))) ∧
    (∀ (I : Finset L) (Tc : I → SessionType L),
      T = .branch I Tc →
      ∃ (n : Nat) (J : Finset L) (Sc : J → SessionType L) (hSub : J ⊆ I),
        unfold n S = .branch J Sc ∧
        ∀ j : J, R (Tc ⟨j.val, hSub j.property⟩) (Sc j)) ∧
    (∀ T', T = .mu T' → R (subst T' 0 T) S)

/-- **Asynchronous subtype.** `T` is an asynchronous subtype of `S` when
`(T, S)` is in some subtyping relation. -/
def AsyncSubtype {L : Type u} (T S : SessionType L) : Prop :=
  ∃ R : SessionType L → SessionType L → Prop, IsSubtypingRelation R ∧ R T S

/-- **Asynchronous subtyping is the largest subtyping relation.** The relation
defined by membership in some subtyping relation is itself a subtyping relation
and contains every subtyping relation (Bravetti–Carbone–Zavattaro, Definition
2.4: `T ≤ S` when `(T, S) ∈ R` for some subtyping relation `R`, the largest
relation satisfying the four clauses). -/
public theorem_wanted asyncSubtype_isLargest {L : Type u} :
  IsSubtypingRelation (AsyncSubtype (L := L)) ∧
  ∀ R : SessionType L → SessionType L → Prop,
    IsSubtypingRelation R → ∀ T S, R T S → AsyncSubtype T S

end Cslib.AsyncSubtyping
