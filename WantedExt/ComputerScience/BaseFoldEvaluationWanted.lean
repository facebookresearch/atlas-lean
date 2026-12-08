/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.FoldableLinearCode
public import WantedExt.Complexity.KeyTheorems.AlgebrizationWanted
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Folding a foldable encoding computes a multilinear evaluation
-/

@[expose] public section

namespace Cslib.CodingTheory.BaseFold

open LinearCode
open scoped BigOperators
open MetaMathlibExt.Complexity.KeyTheorems.Algebrization

/-- Contiguous-half indexing, using the block order of `FoldableLinearCode.blocks`. -/
def halfIndex (k i : ℕ) :
    Fin (k * 2 ^ i) ⊕ Fin (k * 2 ^ i) ≃ Fin (k * 2 ^ (i + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]))

/-- At position `j`, evaluate at `r` the affine polynomial through `(t, a)` and `(t′, b)`,
where `a = w[j]`, `b = w[j + n]` and `t ≠ t′` are the two scales. -/
def foldWord {F : Type*} [Field F] {c k₀ d : ℕ}
    (C : FoldableLinearCode F c k₀ d) (i : Fin d) (r : F)
    (w : Fin ((c * k₀) * 2 ^ i.succ.val) → F) :
    Fin ((c * k₀) * 2 ^ i.val) → F := fun j =>
  let a := w (halfIndex (c * k₀) i.val (Sum.inl j))
  let b := w (halfIndex (c * k₀) i.val (Sum.inr j))
  a + (a - b) / (C.leftScale i j - C.rightScale i j) * (r - C.leftScale i j)

/-- Index the coefficient of the squarefree monomial with support `a`.
Variable `n` selects the right half at depth `n + 1`; variable zero is the least
significant bit. This is the recursive contiguous-half order. -/
def coefficientIndex : (n : ℕ) → (Fin n → Bool) → Fin (1 * 2 ^ n)
  | 0, _ => 0
  | n + 1, a => halfIndex 1 n
      (if a (Fin.last n) then Sum.inr (coefficientIndex n (a ∘ Fin.castSucc))
        else Sum.inl (coefficientIndex n (a ∘ Fin.castSucc)))

/-- The multilinear polynomial whose monomial coefficients are the message entries. -/
noncomputable def coefficientPolynomial {F : Type*} [Field F] (n : ℕ)
    (m : Fin (1 * 2 ^ n) → F) : MvPolynomial (Fin n) F :=
  ∑ a : Fin n → Bool, MvPolynomial.C (m (coefficientIndex n a)) *
    ∏ i : Fin n, if a i then MvPolynomial.X i else 1

/-- **Fold-step identity and terminal multilinear evaluation for foldable codes.** Over any field,
one fold of an encoded message is the lower-level encoding of `m₀ + r m₁`, with contiguous halves.
The divisor in `foldWord` is nonzero by `C.scale_ne`.

When `k₀ = 1`, a trajectory starting at the level-`d` encoding and folding with
challenges `r₁, …, r_d` ends at the base encoding of the scalar
`coefficientPolynomial d m` evaluated at `(r_d, …, r₁)`. Thus checking its terminal
word against the base encoding of a claimed scalar is equivalent to checking this
evaluation. This is the algebraic compatibility used by lockstep folding and sum-check;
it does not assert the soundness of a complete commitment protocol.

The coefficient representation is related to Boolean interpolation explicitly:
the monomial supported on `a` is the multilinear extension of the Boolean function
testing that every variable in `a` is true. Arbitrary field coefficients weight
these extensions; message entries are not interpreted as a Boolean truth table.
At depth zero the trajectory consists only of its initial word. The base generator
is unrestricted apart from the existing foldable-code hypotheses, so the terminal
codeword need not have every coordinate equal to the evaluation scalar.

Source: Hadas Zeilberger, Binyi Chen, and Ben Fisch, *BaseFold: Efficient Field-Agnostic
Polynomial Commitment Schemes from Foldable Codes*, CRYPTO 2024, §4,
IACR ePrint 2023/1705, https://eprint.iacr.org/2023/1705. -/
theorem_wanted folding_evaluation {F : Type*} [Field F] {c k₀ d : ℕ}
    (C : FoldableLinearCode F c k₀ d) :
    (∀ (i : Fin d) (m : Fin (k₀ * 2 ^ i.succ.val) → F) (r : F),
      foldWord C i r (encode (C.generator i.succ) m) =
        encode (C.generator i.castSucc)
          (fun j => m (halfIndex k₀ i.val (Sum.inl j)) +
            r * m (halfIndex k₀ i.val (Sum.inr j)))) ∧
    ∀ hbase : k₀ = 1,
      let C₁ : FoldableLinearCode F c 1 d := hbase ▸ C
      ∀ (m : Fin (1 * 2 ^ d) → F) (r : Fin d → F)
        (w : (i : Fin (d + 1)) → Fin ((c * 1) * 2 ^ i.val) → F),
        w (Fin.last d) = encode (C₁.generator (Fin.last d)) m →
        (∀ i : Fin d, w i.castSucc = foldWord C₁ i (r i.rev) (w i.succ)) →
        let v := MvPolynomial.eval (fun i => r i.rev) (coefficientPolynomial d m)
        w 0 = encode (C₁.generator 0) (fun _ => v) ∧
        (∀ s : F, w 0 = encode (C₁.generator 0) (fun _ => s) ↔ v = s) ∧
        ∀ x : Fin d → F,
          MvPolynomial.eval x (coefficientPolynomial d m) =
            ∑ a : Fin d → Bool, m (coefficientIndex d a) *
              multilinearExt (fun b => decide (∀ i, a i = true → b i = true)) x

end Cslib.CodingTheory.BaseFold

end
