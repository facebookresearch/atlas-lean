/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.ExistsUnique
public import Mathlib.Logic.Relation

/-!
# Strand spaces

A strand is identified independently of its trace, so distinct strands may have identical traces.
The node graph has potential communication edges (a send and a receive of the same term, with no
restriction on their strands or indices) and immediate successor edges along each trace. Node
indices are zero-based in Lean, in contrast to the paper's one-based indices. Empty traces have no
nodes. Origination checks all strictly earlier nodes of the same strand, of either sign; unique
origination counts nodes of the whole space. The free term syntax treats texts and keys as disjoint
kinds of atoms, even if their parameter types coincide. These definitions do not impose bundle
conditions or model key inversion, decryption or a penetrator.

## References

* F. Javier Thayer Fábrega, Jonathan C. Herzog and Joshua D. Guttman,
  *Strand Spaces: Proving Security Protocols Correct*, Journal of Computer Security 7 (1999),
  191–230, §2.1, Definitions 2.1–2.3, and §2.4, Axioms 1–2 and Definition 2.11.
-/

@[expose] public section

namespace Cslib.Security.StrandSpaces

/-- **Free message terms.** Text and key atoms are distinct constructors; encryption takes a key
and a payload, and concatenation takes an ordered pair of terms. There are no equations identifying
terms beyond constructor equality, in particular no associativity of concatenation.

Source: Thayer Fábrega, Herzog and Guttman, §2.4, Axioms 1–2. -/
inductive Term (Text Key : Type*) where
  /-- A text atom. -/
  | text (value : Text)
  /-- A key used as a message atom. -/
  | key (value : Key)
  /-- A payload encrypted under a key. -/
  | encrypt (key : Key) (payload : Term Text Key)
  /-- The concatenation of two terms in order. -/
  | concat (left right : Term Text Key)

namespace Term

variable {Text Key : Type*}

/-- **Message subterms.** The least relation containing reflexivity and closed under descent into
an encryption's payload or either operand of concatenation. The key labeling an encryption is not
an additional operand of this relation.

Source: Thayer Fábrega, Herzog and Guttman, §2.4, Definition 2.11. -/
inductive Subterm : Term Text Key → Term Text Key → Prop where
  /-- A term is a subterm of itself. -/
  | refl (a : Term Text Key) : Subterm a a
  /-- A subterm of the payload is a subterm of the encryption. -/
  | encrypt {a g : Term Text Key} (k : Key) : Subterm a g → Subterm a (.encrypt k g)
  /-- A subterm of the left operand is a subterm of the concatenation. -/
  | concat_left {a g : Term Text Key} (h : Term Text Key) : Subterm a g → Subterm a (.concat g h)
  /-- A subterm of the right operand is a subterm of the concatenation. -/
  | concat_right {a h : Term Text Key} (g : Term Text Key) : Subterm a h → Subterm a (.concat g h)

/-- **Subterms of an encryption.** A subterm of an encryption is either the entire ciphertext
or a subterm of its payload. -/
theorem subterm_encrypt_iff {a g : Term Text Key} {k : Key} :
    Subterm a (.encrypt k g) ↔ a = .encrypt k g ∨ Subterm a g := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | encrypt _ h => exact Or.inr h
  · rintro (rfl | h)
    · exact .refl _
    · exact .encrypt _ h

/-- **Subterms of a text atom.** A text atom has only itself as a subterm. -/
theorem subterm_text_iff {a : Term Text Key} {v : Text} :
    Subterm a (.text v) ↔ a = .text v := by
  refine ⟨?_, fun h => h ▸ .refl _⟩
  intro h
  cases h
  rfl

/-- **Subterms of a concatenation.** A subterm of a concatenation is either the whole term or a
subterm of at least one operand. -/
theorem subterm_concat_iff {a g h : Term Text Key} :
    Subterm a (.concat g h) ↔ a = .concat g h ∨ Subterm a g ∨ Subterm a h := by
  constructor
  · intro hab
    cases hab with
    | refl => exact Or.inl rfl
    | concat_left _ hab => exact Or.inr (Or.inl hab)
    | concat_right _ hab => exact Or.inr (Or.inr hab)
  · rintro (rfl | hab | hab)
    · exact .refl _
    · exact .concat_left _ hab
    · exact .concat_right _ hab

end Term

/-- **Signed terms.** A positive term is a transmission, and a negative term is a reception, each
carrying exactly one message term.

Source: Thayer Fábrega, Herzog and Guttman, §2.1, Definition 2.1. -/
inductive SignedTerm (Text Key : Type*) where
  /-- Transmission of a term (positive sign). -/
  | send (term : Term Text Key)
  /-- Reception of a term (negative sign). -/
  | receive (term : Term Text Key)

/-- **Unsigned part of a signed term.** The message carried by either a send or a receive.

Source: Thayer Fábrega, Herzog and Guttman, §2.1, Definition 2.3(2). -/
def SignedTerm.unsigned {Text Key : Type*} : SignedTerm Text Key → Term Text Key
  | .send t | .receive t => t

/-- **Strand space.** A type `Strand` of identifiers equipped with a trace map to finite lists of
signed terms over `Text` and `Key`. Traces may be empty and the trace map need not be injective.

Source: Thayer Fábrega, Herzog and Guttman, §2.1, Definition 2.2. -/
structure StrandSpace (Text Key Strand : Type*) where
  /-- The finite trace of a strand, listed in execution order. -/
  trace : Strand → List (SignedTerm Text Key)

/- Projecting the trace of a space given by an explicit trace map. -/
theorem StrandSpace.trace_mk {Text Key Strand : Type*} (tr : Strand → List (SignedTerm Text Key))
    (s : Strand) : (StrandSpace.mk tr).trace s = tr s := rfl

namespace StrandSpace

variable {Text Key Strand : Type*} (S : StrandSpace Text Key Strand)

/-- **Nodes of a strand space.** A strand identifier and a zero-based index strictly less than
its trace length. Thus an empty trace has no index and contributes no node.

Source: Thayer Fábrega, Herzog and Guttman, §2.1, Definition 2.3(1–2), with zero-based indices. -/
structure Node where
  /-- The strand to which the node belongs. -/
  strand : Strand
  /-- The node's zero-based position in its strand's trace. -/
  index : Fin (S.trace strand).length

/-- **Signed term at a node.** The trace entry at the node's zero-based position.

Source: Thayer Fábrega, Herzog and Guttman, §2.1, Definition 2.3(2). -/
def term (n : S.Node) : SignedTerm Text Key := (S.trace n.strand).get n.index

/-- **Compute a node's term from a list lookup.** If a lookup in the given trace map at the
node's strand and index returns `some a`, the node's signed term is `a`. -/
theorem term_mk_of_getElem?_eq_some {tr : Strand → List (SignedTerm Text Key)} {s : Strand}
    {i : Fin ((StrandSpace.mk tr).trace s).length} {a : SignedTerm Text Key}
    (h : (tr s)[i.val]? = some a) : term ⟨tr⟩ ⟨s, i⟩ = a := by
  rw [List.getElem?_eq_getElem i.isLt] at h
  exact Option.some.inj h

/-- **Communication edges.** `Communication n m` means that `n` sends and `m` receives the same
message term. There is no condition on the strand identifiers or the trace indices.

Source: Thayer Fábrega, Herzog and Guttman, §2.1, Definition 2.3(3). -/
def Communication (n m : S.Node) : Prop :=
  ∃ a, S.term n = .send a ∧ S.term m = .receive a

/-- **Communication by signs and messages.** With send and receive signs, the edge test reduces to
message equality; with any other pair of signs there is no communication edge. -/
theorem communication_iff {n m : S.Node} : S.Communication n m ↔
    match S.term n, S.term m with
    | .send a, .receive b => a = b
    | _, _ => False := by
  cases hn : S.term n <;> cases hm : S.term m <;> simp [Communication, hn, hm, eq_comm]

/-- **Immediate strand succession.** `Next n m` means that the nodes belong to the same strand
and `m`'s index is one greater than `n`'s.

Source: Thayer Fábrega, Herzog and Guttman, §2.1, Definition 2.3(4). -/
def Next (n m : S.Node) : Prop :=
  n.strand = m.strand ∧ n.index.val + 1 = m.index.val

/- Immediate succession expressed directly in terms of its two input coordinates. -/
theorem next_iff {s t : Strand} {i : Fin (S.trace s).length} {j : Fin (S.trace t).length} :
    S.Next ⟨s, i⟩ ⟨t, j⟩ ↔ s = t ∧ i.val + 1 = j.val := Iff.rfl

/-- **Strict strand precedence.** `Precedes n m` means that a nonempty chain of immediate strand
successions leads from `n` to `m`.

Source: Thayer Fábrega, Herzog and Guttman, §2.1, Definition 2.3(4), relation $\Rightarrow^+$. -/
def Precedes (n m : S.Node) : Prop := Relation.TransGen S.Next n m

private theorem strand_eq_and_lt_of_precedes {n m : S.Node} (h : S.Precedes n m) :
    n.strand = m.strand ∧ n.index.val < m.index.val := by
  induction h with
  | single h => exact ⟨h.1, h.2 ▸ Nat.lt_succ_self _⟩
  | tail _ h ih => exact ⟨ih.1.trans h.1, Nat.lt_trans ih.2 (h.2 ▸ Nat.lt_succ_self _)⟩

private theorem precedes_of_lt (s : Strand) (i : Fin (S.trace s).length) (j : Nat)
    (hj : j < (S.trace s).length) (hij : i.val < j) : S.Precedes ⟨s, i⟩ ⟨s, ⟨j, hj⟩⟩ := by
  by_cases h : i.val + 1 = j
  · exact .single ⟨rfl, h⟩
  · have hk : j - 1 < (S.trace s).length := by omega
    have h' := precedes_of_lt s i (j - 1) hk (by omega)
    exact Relation.TransGen.tail h' ⟨rfl, by
      change (j - 1) + 1 = j
      omega⟩
termination_by j
decreasing_by omega

/-- **Strict strand precedence by index.** A nonempty chain of successor edges connects two
nodes exactly when they have the same strand identifier and the first index is smaller. -/
theorem precedes_iff {s t : Strand} {i : Fin (S.trace s).length} {j : Fin (S.trace t).length} :
    S.Precedes ⟨s, i⟩ ⟨t, j⟩ ↔ s = t ∧ i.val < j.val := by
  refine ⟨S.strand_eq_and_lt_of_precedes, ?_⟩
  rintro ⟨rfl, h⟩
  exact S.precedes_of_lt s i j.val j.isLt h

/-- **Occurrence at a node.** The term `a` is a subterm of the unsigned message at `n`, regardless
of whether the node is a send or a receive.

Source: Thayer Fábrega, Herzog and Guttman, §2.1, Definition 2.3(5). -/
def Occurs (a : Term Text Key) (n : S.Node) : Prop := a.Subterm (S.term n).unsigned

/-- **Occurrence in a send or receive.** For either sign, occurrence is the subterm test on the
message carried by that sign. -/
theorem occurs_iff {a : Term Text Key} {n : S.Node} : S.Occurs a n ↔
    match S.term n with
    | .send b | .receive b => a.Subterm b := by
  cases h : S.term n <;> simp [Occurs, SignedTerm.unsigned, h]

/-- **Origination at a node.** The term `a` occurs at the send node `n`, and does not occur at any
strictly preceding node of `n`'s strand, whether that earlier node is a send or a receive.

Source: Thayer Fábrega, Herzog and Guttman, §2.1, Definition 2.3(6–7). -/
def Originates (a : Term Text Key) (n : S.Node) : Prop :=
  (∃ b, S.term n = .send b) ∧ S.Occurs a n ∧ ∀ m, S.Precedes m n → ¬ S.Occurs a m

/-- **Origination by the sign at the node.** At a receive it is false. At a send it is equivalent
to the subterm condition on its message together with absence at all strictly preceding nodes. -/
theorem originates_iff {a : Term Text Key} {n : S.Node} : S.Originates a n ↔
    match S.term n with
    | .send b => a.Subterm b ∧ ∀ m, S.Precedes m n → ¬ S.Occurs a m
    | .receive _ => False := by
  cases h : S.term n <;> simp [Originates, S.occurs_iff, h]

/-- **Unique origination.** The term `a` originates at exactly one node in the entire strand space.
In particular, zero originating nodes do not suffice.

Source: Thayer Fábrega, Herzog and Guttman, §2.1, Definition 2.3(8). -/
def UniquelyOriginating (a : Term Text Key) : Prop := ∃! n, S.Originates a n

/- Unique origination is the unique existence of a node satisfying `Originates`. -/
theorem uniquely_originating_iff {a : Term Text Key} :
    S.UniquelyOriginating a ↔ ∃! n, S.Originates a n := Iff.rfl

end StrandSpace
end Cslib.Security.StrandSpaces
