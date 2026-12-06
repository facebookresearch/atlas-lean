/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Order.CompleteBooleanAlgebra

@[expose] public section

namespace Cslib.Logic.SeparationLogic

/-- The source's persistence rules: elimination, idempotence, commutation with arbitrary
meets and existential quantification, and separation of a persistent conjunct.
The order homomorphism supplies monotonicity. Arbitrary meets include the empty family,
so meet commutation yields `⊤ ≤ box ⊤`. Monotonicity supplies the reverse inequality in
existential commutation. -/
public def IsPersistenceModality {iProp : Type*} [Order.Frame iProp] [CommMonoid iProp]
    (box : iProp →o iProp) : Prop :=
  (∀ P, box P ≤ P) ∧
  (∀ P, box P ≤ box (box P)) ∧
  (∀ s : Set iProp, box (sInf s) = sInf (box '' s)) ∧
  (∀ s : Set iProp, box (sSup s) ≤ sSup (box '' s)) ∧
  (∀ P Q, box P ⊓ Q ≤ box P * Q)

/-- A monotone update is a strong monad for separating conjunction when it admits return,
flattens nested updates, and permits framing by an arbitrary assertion. -/
public def IsStrongUpdate {iProp : Type*} [Preorder iProp] [Mul iProp]
    (update : iProp →o iProp) : Prop :=
  (∀ P, P ≤ update P) ∧
  (∀ P, update (update P) ≤ update P) ∧
  (∀ P Q, update P * Q ≤ update (P * Q))

/-- **Impredicative invariants paradox.** In an affine higher-order separation logic,
invariants that open without a later and a one-way start/finished token protocol entail
an update of false. The two masked updates are strong monads, and mask zero weakens to
mask one.

Here `≤` is entailment, `⊤` and `⊥` are logical true and false, `*` is separating conjunction,
and `1` is its unit. A frame supplies intuitionistic implication and arbitrary quantification
by meets and joins, including quantification over `iProp`; the commutative quantale supplies
separating implication. The hypothesis `haffine` is the source's affine BI convention,
allowing resources to be discarded and identifying `1` with `⊤` in this algebraic model.
Persistence and strong-update rules are written out in `IsPersistenceModality` and
`IsStrongUpdate`.

Sources: R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer,
*Iris from the ground up: a modular foundation for higher-order concurrent separation logic*,
Journal of Functional Programming 28, e20 (2018), §8.2, Theorem 9,
https://doi.org/10.1017/S0956796818000151; *The Iris 3.1 documentation* (April 29, 2019),
§11.2, Theorem 4, Definition 24 and Lemmas 3–4, with its laws of affine bunched implications
and persistence, https://plv.mpi-sws.org/iris/appendix-3.1.pdf. -/
public theorem_wanted impredicative_invariants_paradox {iProp I G : Type*}
    [Order.Frame iProp] [CommMonoid iProp] [IsQuantale iProp]
    (haffine : ∀ P Q : iProp, P * Q ≤ P)
    (box : iProp →o iProp) (hbox : IsPersistenceModality box)
    (update : Fin 2 → iProp →o iProp) (hupdate : ∀ m, IsStrongUpdate (update m))
    (hweaken : ∀ P, update 0 P ≤ update 1 P)
    (inv : I → iProp → iProp) (S F : G → iProp)
    (hinv_alloc : ∀ P, P ≤ update 1 (⨆ ι, inv ι P))
    (hinv_persist : ∀ ι P, inv ι P ≤ box (inv ι P))
    (hinv_open : ∀ ι P Q R, P * Q ≤ update 0 (P * R) →
      inv ι P * Q ≤ update 1 R)
    (hstart_alloc : ⊤ ≤ update 0 (⨆ γ, S γ))
    (hstart_finish : ∀ γ, S γ ≤ update 0 (F γ))
    (hstart_not_finished : ∀ γ, S γ * F γ ≤ ⊥)
    (hfinished_dup : ∀ γ, F γ ≤ F γ * F γ) :
    ⊤ ≤ update 1 ⊥

end Cslib.Logic.SeparationLogic
