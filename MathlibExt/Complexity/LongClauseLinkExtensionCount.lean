/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Auxiliary truth assignments in the three-literal clause chain -/

@[expose] public section
namespace ClauseLinks

/-- **Enumerate consistent auxiliary bits for the rest of a split clause.**
The incoming link is $a$. Each interior literal $x$ requires either a false incoming
link, a true literal, or a true outgoing link. The trailing pair has disjunction $q$.
Starting with incoming true and prepending the disjunction of the first pair implements
the special initial clause, which has no incoming link of its own.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Theorem 6.5.14, long-clause conversion, pp. 233–234,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This enumerates
extensions of the long-clause gadget after fixing its original literals. -/
def extensions (a : Bool) : List Bool → Bool → List (List Bool)
  | [],q => if !a || q then [[]] else []
  | x::s,q => (if !a || x then (extensions false s q).map (false::·) else []) ++
    (extensions true s q).map (true::·)

/-- **Propagate two counts backwards instead of materializing auxiliary assignments.**
The first component counts completions for an incoming false link, and the second for a
true link. The outgoing-true branch is always legal. The outgoing-false branch is legal
when the incoming link is false or the current original literal is true.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Theorem 6.5.14, long-clause conversion, pp. 233–234,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This two-count
evaluation quantifies the source gadget's extension freedom. -/
def counts : List Bool → Bool → Nat × Nat
  | [],q => (1,q.toNat)
  | x::s,q => let (u,v) := counts s q; (u+v,(if x then u else 0)+v)

/-- **The recurrence counts distinct extensions and recovers the original disjunction.**
Let $p,q$ be the truth values of the disjunctions of the first and final literal pairs.
The resulting number is positive exactly when at least one original literal is true. With
all literals true every auxiliary bit is free, giving exponentially many completions.
No correspondence between different assignments to shared original variables is assumed.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Theorem 6.5.14, long-clause conversion, pp. 233–234,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source gives an
equisatisfiable conversion. The exact counts here explain why equisatisfiability of this
particular chain need not preserve the number of witnesses. -/
theorem census (p q : Bool) (s : List Bool) :
    let ws := extensions true (p::s) q
    ws.Nodup ∧ (∀ w ∈ ws, w.length=s.length+1) ∧ ws.length=(counts (p::s) q).2 ∧
    (0<ws.length ↔ p || s.any id || q) ∧
    (extensions true (List.replicate (s.length+1) true) true).length=2^(s.length+1) := by
  have inv (u : List Bool) (a : Bool) : (extensions a u q).Nodup ∧
      (∀ w ∈ extensions a u q, w.length=u.length) ∧
      (extensions a u q).length=(if a then (counts u q).2 else (counts u q).1) ∧
      (0<(extensions a u q).length ↔ !a || u.any id || q) := by
    induction u generalizing a with
    | nil => cases a <;> cases q <;> simp [extensions,counts]
    | cons x u ih =>
      obtain ⟨dn,dl,du,dp⟩ := ih false; obtain ⟨en,el,ev,ep⟩ := ih true
      cases a <;> cases x <;> simp_all [extensions,counts,List.nodup_append,
        List.Nodup.map List.cons_injective] <;> grind
  have full (n : Nat) : counts (List.replicate n true) true=(2^n,2^n) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,counts,ih,pow_succ]; omega
  have num (u : List Bool) (a : Bool) : (extensions a u true).length=
      if a then (counts u true).2 else (counts u true).1 := by
    induction u generalizing a with
    | nil => cases a <;> rfl
    | cons x u ih => cases a <;> cases x <;> simp [extensions,counts,ih]
  simpa [num,full,Bool.or_assoc] using inv (p::s) true

end ClauseLinks
