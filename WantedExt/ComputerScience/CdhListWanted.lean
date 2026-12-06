/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.Assumptions
public import Cslib.Crypto.Negligible

/-!
# Computational Diffie–Hellman hardness against polynomial-size lists

The asymptotic list-CDH result, with the CDH experiment from
`CSLibExt.Crypto.PublicKey.Assumptions` and CSLib's `Negligible` predicate.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Assumptions

open Cslib.Probability.PMF (uniformOfFintype)

/-- The list-CDH experiment samples independent uniform exponents and adversary coins,
and succeeds exactly when the list contains the Diffie–Hellman value. The generator is
fixed public data, so the adversary may depend on it. -/
noncomputable def cdhListGame {G S : Type} [CommGroup G] [DecidableEq G]
    (q : ℕ) [NeZero q] [Fintype S] [Nonempty S] (g : G)
    (A : G → G → S → List G) : PMF Bool :=
  (uniformOfFintype (ZMod q × ZMod q × S)).map fun ω =>
    decide (gpow g (ω.1 * ω.2.1) ∈ A (gpow g ω.1) (gpow g ω.2.1) ω.2.2)

/-- **Polynomial-list CDH hardness.** In a family of finite prime-order groups satisfying
CDH, every probabilistic polynomial-time adversary given `(g, g^α, g^β)` that returns at
most `ℓ(n)` candidates, for a polynomially bounded `ℓ`, includes `g^(αβ)` only with
negligible probability.

Admissibility is a predicate on whole adversary families, to be instantiated with the
intended PPT class. The explicit `hselection` hypothesis records its closure under running
an admissible list adversary and selecting a uniformly random position from a polynomial
range. Coins are uniform in finite nonempty types, as in `cdhGame`; the additional position
is independent. The reduction uses `p(n) + 1` positions and returns the identity for missing
entries, covering empty lists and zero bounds without assuming distinct candidates. On
list success it loses a factor of at most `p(n) + 1`, which is polynomial. The majorant `p`
avoids imposing computability on the size-bound function `ℓ`.

Source: D. Cash, E. Kiltz and V. Shoup, "The Twin Diffie–Hellman Problem and Applications",
Journal of Cryptology 22(4), 2009, pp. 470–504. -/
theorem_wanted cdh_list_negligible (G S : ℕ → Type)
    [∀ n, CommGroup (G n)] [∀ n, DecidableEq (G n)] [∀ n, Fintype (G n)]
    [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (q : ℕ → ℕ) [∀ n, NeZero (q n)] (g : (n : ℕ) → G n)
    (hprime : ∀ n, (q n).Prime) (hcard : ∀ n, Fintype.card (G n) = q n)
    (hgen : ∀ n (x : G n), x ∈ Subgroup.zpowers (g n))
    (AdmissibleCDH : (R : ℕ → Type) →
      ((n : ℕ) → G n → G n → R n → G n) → Prop)
    (AdmissibleList : ((n : ℕ) → G n → G n → S n → List (G n)) → Prop)
    (hCDH : ∀ (R : ℕ → Type) [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
      (B : (n : ℕ) → G n → G n → R n → G n), AdmissibleCDH R B →
        Negligible (fun n => (cdhGame (q n) (g n) (B n) true).toNNReal))
    (ℓ : ℕ → ℕ) (p : Polynomial ℕ) (hpoly : ∀ n, ℓ n ≤ p.eval n)
    (hselection : ∀ (A : (n : ℕ) → G n → G n → S n → List (G n)),
      AdmissibleList A → AdmissibleCDH (fun n => S n × Fin (p.eval n + 1))
        (fun n X Y coins => (A n X Y coins.1).getD coins.2.val 1))
    (A : (n : ℕ) → G n → G n → S n → List (G n)) (hA : AdmissibleList A)
    (hsize : ∀ n X Y s, (A n X Y s).length ≤ ℓ n) :
    Negligible (fun n => (cdhListGame (q n) (g n) (A n) true).toNNReal)

end Cslib.Crypto.PublicKey.Assumptions
