/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Parallel PCP queries by transposing independent runs

The proof is one shared array, including when different query slots ask for the same address.
Rows of the query matrix describe single executions. Each column becomes one lookup in a new
proof, whose addresses and answers are tuples. Only the coordinatewise lift of an ordinary
proof is guaranteed to have the same behavior as independent executions on that proof.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
joint draft, Definition 19.1, Remark 19.2 and Table 19.1, pp. 385–386,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The verifier is nonadaptive at a fixed
input, as required by the displayed query matrix. No parallel soundness estimate is assumed.
-/

public section

namespace ComplexityTheory.TupleProof

open Finset

/-- **Parallel query columns and their shared proof replies.**
Given $k$ base tapes, form one tuple address for each of the $q$ base query slots. Read the tuple
proof at that address and retain the address and reply together. The list is in query-slot order,
so repeated addresses are accounted for rather than treated as new proof entries.

Source: Arora and Barak, 8 January 2007 draft, Definition 19.1, pp. 385–386,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the displayed transposition of the
query matrix; the transcript records one proof answer per column. -/
@[expose] def transcript {R I A : Type*} {q k : ℕ} (query : R → Fin q → I)
    (proof : (Fin k → I) → Fin k → A) (tapes : Fin k → R) :
    List ((Fin k → I) × (Fin k → A)) := List.ofFn fun j ↦
  let address i := query (tapes i) j
  (address, proof address)

/-- **Acceptance of the parallel shared-table verifier.**
Read the $q$ columns, reconstruct the $q$ answers for each of the $k$ runs, and require every
run's predicate to accept. The predicate may use its own tape. With zero repetitions the final
conjunction is true; with zero query slots a run uses its predicate on the empty answer vector.

Source: Arora and Barak, 8 January 2007 draft, Definition 19.1, p. 386,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This evaluates each row on values read
from one shared tuple proof, which need not be a product proof. -/
@[expose] def accept {R I A : Type*} {q k : ℕ} (query : R → Fin q → I)
    (test : R → (Fin q → A) → Bool) (proof : (Fin k → I) → Fin k → A) (tapes : Fin k → R) : Bool :=
  let log := transcript query proof tapes
  decide (∀ i, test (tapes i) (fun j ↦
    (log[j.val]'(by simp [log, transcript, j.isLt])).2 i) = true)

private def base {R I A : Type*} {q : ℕ} (query : R → Fin q → I) (test : R → (Fin q → A) → Bool)
    (proof : I → A) (r : R) := test r (fun j ↦ proof (query r j))

private theorem accepts_iff {R I A : Type*} {q k : ℕ} (query : R → Fin q → I)
    (test : R → (Fin q → A) → Bool) (proof : (Fin k → I) → Fin k → A) (rs : Fin k → R) :
    accept query test proof rs = true ↔ ∀ i,
      test (rs i) (fun j ↦ proof (fun u ↦ query (rs u) j) i) = true := by
  simp [accept, transcript]

/-- **The coordinatewise proof gives exactly the product acceptance count.**
Suppose base tape $r$ reads positions determined by $r$ alone, then checks the resulting symbols.
For a fixed proof $p$, use the tuple proof sending $(i_1,\ldots,i_k)$ to $(p(i_1),\ldots,p(i_k))$.
Exactly $a^k$ of the independent ordered tape tuples accept, where $a$ counts accepting base
tapes. The transcript contains $q$ tuple replies, over $|A|^k$ symbols and $|I|^k$ addresses.
This applies to the honest lift, not to the maximum over arbitrary tuple proofs.

Source: Arora and Barak, 8 January 2007 draft, Definition 19.1, Remark 19.2 and Table 19.1,
p. 386, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the lifted proof,
perfect completeness and parameter changes. The exact finite count uses independent tapes. -/
theorem lifted_count {R I A : Type*} [Fintype R] [Fintype I] [Fintype A] {q : ℕ} (k : ℕ)
    (query : R → Fin q → I) (test : R → (Fin q → A) → Bool) (p : I → A) :
    let lift := fun (u : Fin k → I) (i : Fin k) ↦ p (u i)
    (univ.filter (fun rs ↦ accept query test lift rs)).card =
      (univ.filter (fun r ↦ test r (fun j ↦ p (query r j)))).card ^ k ∧
    (∀ rs, (transcript query lift rs).length = q) ∧
    Fintype.card (Fin k → I) = Fintype.card I ^ k ∧
    Fintype.card (Fin k → A) = Fintype.card A ^ k := by
  classical
  intro lift
  let good := univ.filter (fun r ↦ base query test p r)
  have he : univ.filter (fun rs ↦ accept query test lift rs) =
      Fintype.piFinset (fun _ : Fin k ↦ good) := by
    ext rs; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, good, accepts_iff]
    rfl
  rw [he, Fintype.card_piFinset_const]; exact ⟨rfl, fun _ ↦ List.length_ofFn, by simp, by simp⟩

/-- **Perfect completeness transfers in both directions for positive repetition.**
A base proof accepted on every tape has a tuple proof accepted on every tuple of tapes. Conversely,
if any shared tuple proof always accepts and $k>0$, use the first answer coordinate at diagonal
addresses as a base proof. Testing diagonal tape tuples proves that this one proof accepts on all
base tapes. No factorization or consistency assumption on the given tuple proof is needed.

Source: Arora and Barak, 8 January 2007 draft, Remark 19.2, p. 386,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The forward direction is the source's
perfect-completeness construction; the reverse is the diagonal restriction proved here. -/
theorem perfect_iff {R I A : Type*} {q k : ℕ} (hk : 0 < k) (query : R → Fin q → I)
    (test : R → (Fin q → A) → Bool) :
    (∃ p : I → A, ∀ r, test r (fun j ↦ p (query r j)) = true) ↔
    ∃ proof : (Fin k → I) → Fin k → A, ∀ rs, accept query test proof rs = true := by
  constructor
  · rintro ⟨p, hp⟩; exact ⟨fun u i ↦ p (u i), fun rs ↦ (accepts_iff ..).mpr (fun i ↦ hp (rs i))⟩
  · rintro ⟨p, hp⟩
    let i : Fin k := ⟨0, hk⟩
    exact ⟨fun a ↦ p (fun _ ↦ a) i, fun r ↦ (accepts_iff ..).mp (hp (fun _ ↦ r)) i⟩

end ComplexityTheory.TupleProof
