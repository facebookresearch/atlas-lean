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
A target `t` determines the set `points t` to puncture. For single-point puncturing use targets
`x : X` and `points x = {x}`: a challenge vector on the singleton contains just one value. For
set puncturing use targets `S : Finset X` and `points S = S`. The set challenge is joint: it
compares all the true evaluations in `S` with independent uniform replacements, not just one
coordinate chosen within `S` as in Sahai and Waters, Definition 7 of the ePrint version.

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

variable {K X Y PK T S R : ℕ → Type*}
variable [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
variable [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
variable [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)] [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
variable (points : (n : ℕ) → T n → Finset (X n))
variable (F : (n : ℕ) → K n → X n → Y n) (puncture : (n : ℕ) → K n → T n → PK n)
variable (eval : (n : ℕ) → PK n → X n → Option (Y n))
variable (AdmPRF : ((n : ℕ) → S n → OracleComp (X n) (Y n) Bool) → Prop)
variable (AdmPuncture : ((n : ℕ) → R n → Σ t : T n, PK n → (points n t → Y n) → Bool) → Prop)

/-- **Puncturable pseudorandom functions.** At every security parameter the keys, outputs and
both coin types are finite and nonempty, and the input type is finite with decidable equality.
`F` must be `PRFSecure` relative to `AdmPRF`. For every key `k` and target `t`, evaluation with
`puncture n k t` must return `some (F n k x)` whenever `x ∉ points n t`; it is unrestricted on the
puncture set. For every family in `AdmPuncture`, the absolute difference in acceptance
probability of the two selective experiments must be negligible. The real challenge is the
restriction of `F n k` to `points n t`; the ideal challenge is the restriction of an independent
uniform function on the input type. The empty set gives an empty challenge in both worlds and
requires correctness everywhere. A singleton gives a one-value challenge. There is no direct
running-time condition: the two adversary classes are parameters.

This is the selective notion of Sahai and Waters, Definition 7 (IACR ePrint 2013/454), with
explicit ordinary PRF security and a joint challenge in the set case. -/
def IsPuncturablePRF : Prop :=
  PRFSecure F AdmPRF ∧
    (∀ n k t x, x ∉ points n t → eval n (puncture n k t) x = some (F n k x)) ∧
    AsymptoticallySecure (fun n A =>
      advantage
        (punctureGame (puncture n) (fun k t => PMF.pure (fun x : points n t => F n k x)) A)
        (punctureGame (puncture n) (fun _ t =>
          (U (X n → Y n)).map fun f (x : points n t) => f x) A)) AdmPuncture

variable {points F puncture eval AdmPRF AdmPuncture}

/-- **Ordinary PRF security.** A family satisfying the puncturable PRF predicate is a secure PRF
against its ordinary admissible distinguisher families. -/
theorem IsPuncturablePRF.prfSecure
    (h : IsPuncturablePRF points F puncture eval AdmPRF AdmPuncture) :
    PRFSecure F AdmPRF := h.1

/-- **Evaluation off the puncture.** For a puncturable PRF, evaluating the punctured key at an
input outside its target set gives the original keyed function value. -/
theorem IsPuncturablePRF.eval_puncture
    (h : IsPuncturablePRF points F puncture eval AdmPRF AdmPuncture)
    {n : ℕ} (k : K n) {t : T n} {x : X n} (hx : x ∉ points n t) :
    eval n (puncture n k t) x = some (F n k x) := h.2.1 n k t x hx

/-- **Selective security.** For a puncturable PRF, the two games supplying the punctured key
with its true values or independent uniform replacements satisfy `AsymptoticallySecure`
relative to the given selective adversary class. -/
theorem IsPuncturablePRF.selectivelySecure
    (h : IsPuncturablePRF points F puncture eval AdmPRF AdmPuncture) :
    AsymptoticallySecure (fun n A => advantage
      (punctureGame (puncture n) (fun k t => PMF.pure (fun x : points n t => F n k x)) A)
      (punctureGame (puncture n) (fun _ t =>
        (U (X n → Y n)).map fun f (x : points n t) => f x) A)) AdmPuncture := h.2.2

end Security

end Cslib.Crypto.PRF
