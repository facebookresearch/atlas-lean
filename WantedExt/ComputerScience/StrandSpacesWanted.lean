/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Security.StrandSpaces

namespace Cslib.Security.StrandSpaces

/-- **Strand spaces.** For texts `Text`, keys `Key` and strand identifiers `Strand`, a strand
space has the prescribed finite signed traces `tr` over the free algebra `Term Text Key`.
The constructors `Term.text`, `Term.key`, `Term.encrypt` and `Term.concat` freely generate
messages; `SignedTerm.send` and `SignedTerm.receive` give their positive and negative signs.
The subterm relation is the least reflexive relation closed under encryption payloads and
both concatenands; an encryption's key label contributes no additional subterm.

Nodes are the existing `StrandSpace.Node`: a strand `s` and an index in
`Fin (S.trace s).length`. The paper's one-based position is `n.index.val + 1`.
Their terms are trace entries. Communication joins a transmission to a reception of the
same message; succession joins consecutive positions on the same strand; strict precedence
is its nonempty transitive closure, equivalently increasing positions on the same strand.
Occurrence ignores the sign. Origination requires a transmission containing the term and
absence at every earlier node, of either sign. Unique origination means exactly one
originating node in the entire space. No finiteness or nonemptiness of the atom or strand
sets, nor injectivity of the trace mapping, is required.

Source: F. J. Thayer Fábrega, J. C. Herzog and J. D. Guttman,
*Strand spaces: proving security protocols correct*, Journal of Computer Security 7 (1999),
191–230, §2.1, Definitions 2.1–2.3, and §2.4, Axioms 1–2 and Definition 2.11. -/
def_wanted strandSpace (Text Key Strand : Type*) (tr : Strand → List (SignedTerm Text Key)) :
    {S : StrandSpace Text Key Strand //
      S.trace = tr ∧
      (∀ a : Term Text Key, a.Subterm a) ∧
      (∀ (a g : Term Text Key) (k : Key),
        a.Subterm (.encrypt k g) ↔ a = .encrypt k g ∨ a.Subterm g) ∧
      (∀ a g h : Term Text Key,
        a.Subterm (.concat g h) ↔ a = .concat g h ∨ a.Subterm g ∨ a.Subterm h) ∧
      (∀ R : Term Text Key → Term Text Key → Prop,
        (∀ a, R a a) →
        (∀ (a g : Term Text Key) (k : Key), R a g → R a (.encrypt k g)) →
        (∀ a g h : Term Text Key, R a g → R a (.concat g h)) →
        (∀ a g h : Term Text Key, R a h → R a (.concat g h)) →
        ∀ a b : Term Text Key, a.Subterm b → R a b) ∧
      (∀ (k : Key) (g : Term Text Key),
        (Term.key k).Subterm (.encrypt k g) ↔ (Term.key k).Subterm g) ∧
      (∀ n : S.Node, 1 ≤ n.index.val + 1 ∧ n.index.val + 1 ≤ (S.trace n.strand).length) ∧
      (∀ n : S.Node, S.term n = (S.trace n.strand).get n.index) ∧
      (∀ n m : S.Node, S.Communication n m ↔
        ∃ a : Term Text Key, S.term n = .send a ∧ S.term m = .receive a) ∧
      (∀ n m : S.Node, S.Next n m ↔
        n.strand = m.strand ∧ n.index.val + 1 = m.index.val) ∧
      (∀ n m : S.Node, S.Precedes n m ↔ Relation.TransGen S.Next n m) ∧
      (∀ n m : S.Node, S.Precedes n m ↔
        n.strand = m.strand ∧ n.index.val < m.index.val) ∧
      (∀ (a : Term Text Key) (n : S.Node),
        S.Occurs a n ↔ a.Subterm (S.term n).unsigned) ∧
      (∀ (a : Term Text Key) (n : S.Node), S.Originates a n ↔
        (∃ b : Term Text Key, S.term n = .send b) ∧
          S.Occurs a n ∧ ∀ m : S.Node, S.Precedes m n → ¬ S.Occurs a m) ∧
      (∀ a : Term Text Key, S.UniquelyOriginating a ↔ ∃! n : S.Node, S.Originates a n)}

end Cslib.Security.StrandSpaces
