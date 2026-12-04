/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.PRF
import CSLibExt.Crypto.Framework.Presampling

/-!
# Puncturable pseudorandom functions

`IsPuncturablePRF` adds exact correctness off the puncture and selective security to `PRFSecure`.
The puncturing algorithm takes any input point, and the selective adversary can name any input
point as its target. Nonempty input types at every parameter prevent an empty domain at one
parameter from ruling out all selective adversary families. The admissibility class itself can
still be empty. `IsSetPuncturablePRF` separately treats finite subsets as targets. Its
challenge is joint: it compares all the true evaluations in the chosen set with independent
uniform replacements. Sahai and Waters, Definition 7 of the ePrint version, also challenges the
whole set; here the vector is indexed by its members rather than serialized in lexicographic
order.

`punctureGame` uses the same finite uniform-key convention as `PRFSecure`. The first phase uses
only its own coins and returns both the target and a continuation, so the test can retain its
state but the target cannot depend on the key. Input and output spaces are arbitrary finite types;
`Fin l → Bool` recovers the strings of length `l`. As in `PRFSecure`, admissibility is supplied
by the caller. The intended classes encode efficient distinguishers, including any bound on the
size of the selected sets. This file does not formalize the running time of the scheme algorithms
or prove that any construction is puncturable.

## References

* Amit Sahai and Brent Waters, *How to Use Indistinguishability Obfuscation: Deniable Encryption,
  and More*, STOC 2014, pp. 475–484; IACR ePrint 2013/454, Definition 7 (PRF variants).
-/

@[expose] public section

namespace Cslib.Crypto.PRF

open Cslib.Crypto.Framework (AsymptoticallySecure advantage)

local notation "U" => Cslib.Probability.PMF.uniformOfFintype

/-- **Selective puncture experiment.** With finite nonempty coin and key types `R` and `K`, draw
uniform coins `r` and run `A r` to obtain a target `t : T` and a Boolean test of a punctured key
and a challenge in `V t`. Independently draw a uniform key `k`, sample a challenge from
`challenge k t`, and give that challenge and `puncture k t` to the test. The experiment returns
the distribution of the test's output. -/
noncomputable def punctureGame {K T PK R : Type*} {V : T → Type*}
    [Fintype K] [Nonempty K] [Fintype R] [Nonempty R]
    (puncture : K → T → PK) (challenge : K → (t : T) → PMF (V t))
    (A : R → Σ t : T, PK → V t → Bool) : PMF Bool :=
  (U R).bind fun r => (U K).bind fun k =>
    (challenge k (A r).1).map ((A r).2 (puncture k (A r).1))

section GameLaws

variable {K T PK R : Type*} {V : T → Type*} [Fintype K] [Nonempty K] [Fintype R] [Nonempty R]
variable (puncture : K → T → PK) (A : R → Σ t : T, PK → V t → Bool)

/-- **Deterministic selective challenge.** For finite nonempty coin and key types, if the
challenge is always `value k t`, the selective puncture experiment can be sampled by running
the test on a single uniform pair `(r, k)` of adversary coins and key. -/
theorem punctureGame_pure (value : K → (t : T) → V t) :
    punctureGame puncture (fun k t => PMF.pure (value k t)) A =
      (U (R × K)).map fun (r, k) => (A r).2 (puncture k (A r).1) (value k (A r).1) := by
  rw [punctureGame, Framework.uniformOfFintype_map_prod]
  congr 1
  funext r
  simp only [PMF.pure_map]
  exact PMF.bind_pure_comp _ _

/-- **Presampling selective challenge randomness.** For finite nonempty coin, key and tape types,
if a challenge is the image of a uniform tape under `sample k t`, the experiment can draw coins,
key and tape independently up front. Only the coins are used to choose the target and the test. -/
theorem punctureGame_map_uniform {W : Type*} [Fintype W] [Nonempty W]
    (sample : K → (t : T) → W → V t) :
    punctureGame puncture (fun k t => (U W).map (sample k t)) A =
      (U (R × (K × W))).map fun (r, k, w) => (A r).2 (puncture k (A r).1) (sample k (A r).1 w) := by
  simp only [punctureGame, Framework.uniformOfFintype_map_prod, PMF.map_comp, Function.comp_def]

end GameLaws

section Security

variable {K X Y PK S R : ℕ → Type*}
variable [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
variable [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
variable [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)] [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
variable (F : (n : ℕ) → K n → X n → Y n)

section Point

variable (puncture : (n : ℕ) → K n → X n → PK n)
variable (eval : (n : ℕ) → PK n → X n → Option (Y n))
variable (AdmPRF : ((n : ℕ) → S n → OracleComp (X n) (Y n) Bool) → Prop)
variable (AdmPuncture : ((n : ℕ) → R n → Σ _ : X n, PK n → Y n → Bool) → Prop)

/-- **Puncturable pseudorandom functions.** At each security parameter the key, input, output
and both coin types are finite and nonempty, and inputs have decidable equality.
`F` must be `PRFSecure` relative to `AdmPRF`. For every key `k` and every input `xStar` chosen as
its singleton puncture, evaluating `puncture n k xStar` at a different input `x` must return
`some (F n k x)`. Evaluation at `xStar` is unrestricted. An admissible selective adversary chooses
an input `xStar` with only its own coins, before seeing the key. Its continuation receives the
punctured key and either `F n k xStar` or a fresh independent uniform output. The absolute
difference in acceptance probabilities must be negligible for every family in `AdmPuncture`.
There is no direct running-time condition; the two admissible classes are parameters.

This is the singleton case of Sahai and Waters, Definition 7 (IACR ePrint 2013/454), with
explicit ordinary PRF security. -/
def IsPuncturablePRF : Prop :=
  (∀ n, Nonempty (X n)) ∧ PRFSecure F AdmPRF ∧
    (∀ n k xStar x, x ≠ xStar → eval n (puncture n k xStar) x = some (F n k x)) ∧
    AsymptoticallySecure (fun n A =>
      advantage
        (punctureGame (puncture n) (fun k xStar => PMF.pure (F n k xStar)) A)
        (punctureGame (puncture n) (fun _ _ => U (Y n)) A)) AdmPuncture

variable {F puncture eval AdmPRF AdmPuncture}

/-- **Nonempty input domain.** The input type of a puncturable PRF is nonempty at every security
parameter. -/
theorem IsPuncturablePRF.nonempty_input (h : IsPuncturablePRF F puncture eval AdmPRF AdmPuncture)
    (n : ℕ) : Nonempty (X n) := h.1 n

/-- **Ordinary PRF security.** A family satisfying the puncturable PRF predicate is a secure PRF
against its ordinary admissible distinguisher families. -/
theorem IsPuncturablePRF.prfSecure (h : IsPuncturablePRF F puncture eval AdmPRF AdmPuncture) :
    PRFSecure F AdmPRF := h.2.1

/-- **Evaluation off the puncture.** For every key and every puncture point of a puncturable PRF,
evaluating the punctured key at a different input gives the original keyed function value. -/
theorem IsPuncturablePRF.eval_puncture (h : IsPuncturablePRF F puncture eval AdmPRF AdmPuncture)
    {n : ℕ} (k : K n) {xStar x : X n} (hx : x ≠ xStar) :
    eval n (puncture n k xStar) x = some (F n k x) := h.2.2.1 n k xStar x hx

/-- **Selective security.** For a puncturable PRF, the games supplying the punctured key with
either the true value at the adversary's chosen point or an independent uniform replacement
satisfy `AsymptoticallySecure` relative to the given selective adversary class. -/
theorem IsPuncturablePRF.selectivelySecure
    (h : IsPuncturablePRF F puncture eval AdmPRF AdmPuncture) :
    AsymptoticallySecure (fun n A => advantage
      (punctureGame (puncture n) (fun k xStar => PMF.pure (F n k xStar)) A)
      (punctureGame (puncture n) (fun _ _ => U (Y n)) A)) AdmPuncture := h.2.2.2

end Point

section Set

variable (puncture : (n : ℕ) → K n → Finset (X n) → PK n)
variable (eval : (n : ℕ) → PK n → X n → Option (Y n))
variable (AdmPRF : ((n : ℕ) → S n → OracleComp (X n) (Y n) Bool) → Prop)
variable (AdmPuncture : ((n : ℕ) → R n → Σ t : Finset (X n), PK n → (t → Y n) → Bool) → Prop)

/-- **Joint finite-set puncturability.** With finite key, input, output and both coin types, keys,
outputs and coins nonempty, and decidable equality on inputs, require ordinary `PRFSecure` and
exact evaluation off every finite puncture set `t`. Evaluation inside `t` is unrestricted.
The selective adversary chooses `t` using its own coins and receives the punctured key and a
vector on `t`. It must have negligible distinguishing advantage between the restriction of the
true keyed function and the restriction of an independent uniformly random function. For `t = ∅`
the challenge is the empty vector and correctness is required everywhere. The security conditions
are relative to the supplied admissible classes, with no direct running-time condition.

Definition 7 of Sahai and Waters (IACR ePrint 2013/454) challenges the whole set; here the vector
is indexed by its members rather than serialized in lexicographic order. -/
def IsSetPuncturablePRF : Prop :=
  PRFSecure F AdmPRF ∧
    (∀ n k t x, x ∉ t → eval n (puncture n k t) x = some (F n k x)) ∧
    AsymptoticallySecure (fun n A =>
      advantage
        (punctureGame (puncture n) (fun k t => PMF.pure (fun x : t => F n k x)) A)
        (punctureGame (puncture n) (fun _ t =>
          (U (X n → Y n)).map fun f (x : t) => f x) A)) AdmPuncture

variable {F puncture eval AdmPRF AdmPuncture}

/-- **Evaluation off a finite puncture set.** For a jointly set-puncturable PRF, the punctured key
at any finite set evaluates correctly at every input outside that set. -/
theorem IsSetPuncturablePRF.eval_puncture
    (h : IsSetPuncturablePRF F puncture eval AdmPRF AdmPuncture)
    {n : ℕ} (k : K n) {t : Finset (X n)} {x : X n} (hx : x ∉ t) :
    eval n (puncture n k t) x = some (F n k x) := h.2.1 n k t x hx

end Set

end Security

end Cslib.Crypto.PRF
