/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTape
public import CSLibExt.Crypto.Framework.Asymptotic

/-!
# Efficient adversaries

A single random-tape machine receives a unary security parameter and a valid challenge.
Its deadline is polynomial in the parameter, not a separate program for each parameter.
The response family is the law of that machine's output on each challenge. Negligibility
is the same as in `AsymptoticallySecure`. The separate concrete formulation
`Cslib.Crypto.Framework.ConcretelySecure` restricts adversaries by machine time and
pathwise oracle-query caps rather than an asymptotic negligible-advantage condition.
-/

@[expose] public section

namespace Cslib.Crypto.Framework.EfficientAdversary

open Cslib.Turing MetaMathlibExt.BitstringEncoding

/-- The input word encodes the unary security parameter `n` together with the challenge.
The pair encoding uses a self-delimiting block for the first component.

Source: [Wichs, *Graduate Cryptography, Lecture 4*
(Definition 4 and the remarks after it, pp. 5–6)][wichs2015lecture4] gives the
unary parameter to a machine; the binary pairing convention is derived here. -/
def input (n : ℕ) (challenge : List Bool) : List Bool :=
  bitEncode (List.replicate n true, challenge)

@[simp] lemma decode_input (n : ℕ) (challenge : List Bool) :
    bitDecode (input n challenge) = some (List.replicate n true, challenge) :=
  bitDecode_bitEncode _

/-- A deadline bounds the run of one machine when it has halted by `deadline n` on every
challenge in `X n` and every random tape, with the parameter supplied in unary. The
challenge set is fixed by the experiment; this does not require the same deadline on
words that are not its encoded inputs.

Source: [Wichs, *Graduate Cryptography, Lecture 4*
(§4, p. 5, and Definition 4, pp. 5–6)][wichs2015lecture4] uses worst-case running
time over input words and random tapes. Restricting the bound to the challenge sets
with the parameter in unary is specified here. -/
def HaltsBy {k s : ℕ} (M : RandomTapeTM k s) (X : ℕ → Set (List Bool))
    (deadline : ℕ → ℕ) : Prop :=
  ∀ n (x : X n) (r : ℤ → Bool), (M.run (input n x.val) r (deadline n)).Halted

/-- A uniform adversary is efficient on a family of valid challenge sets if one
polynomial in the security parameter bounds the worst-case time of that same machine
on every valid input and random tape. Its transition table does not depend on the
parameter. This is a strict polynomial bound, not a polynomial bound with a negligible
probability of overrun.

Source: [Wichs, *Graduate Cryptography, Lecture 4*
(§4, p. 5, and Definition 4 with its remarks, pp. 5–6)][wichs2015lecture4] uses
strict polynomial time and a unary parameter. The parameter-wise bound on the valid
challenge sets is specified here. -/
def IsEfficient {k s : ℕ} (M : RandomTapeTM k s) (X : ℕ → Set (List Bool)) : Prop :=
  ∃ p : Polynomial ℕ, HaltsBy M X p.eval

/-- At a given time the response law is the distribution of the word on the output tape
when the random tape has independent fair bits. A valid deadline makes this the law of
the final response on that challenge.

Source: derived here from the random-tape output law. -/
noncomputable def responseLaw {k s : ℕ} (M : RandomTapeTM k s) (n : ℕ)
    (challenge : List Bool) (t : ℕ) : PMF (List Bool) := M.outputLawAt (input n challenge) t

lemma responseLaw_apply {k s : ℕ} (M : RandomTapeTM k s) (n : ℕ)
    (challenge word : List Bool) (t : ℕ) :
    responseLaw M n challenge t word =
      RandomTapeTM.tapeLaw {r | (M.run (input n challenge) r t).output = word} :=
  M.outputLawAt_apply _ _ _

lemma responseLaw_eq_of_halted {k s n t u : ℕ} {M : RandomTapeTM k s} {x : List Bool}
    (ht : ∀ r, (M.run (input n x) r t).Halted) (hu : ∀ r, (M.run (input n x) r u).Halted) :
    responseLaw M n x t = responseLaw M n x u :=
  M.outputLawAt_eq_of_halted (input n x) ht hu

/-- A family of conditional response distributions is a uniform efficient adversary
when one machine and one polynomial deadline realize all of its responses. The same
machine produces the distributions on all valid challenges at all parameters, rather
than choosing a machine separately for each parameter.

Source: [Wichs, *Graduate Cryptography, Lecture 4*
(§4, p. 5, and Definition 4, pp. 5–6)][wichs2015lecture4] uses one probabilistic
machine for all parameter values. The family of response distributions is derived here. -/
def IsUniformFamily (X : ℕ → Set (List Bool))
    (responses : (n : ℕ) → X n → PMF (List Bool)) : Prop :=
  ∃ (k s : ℕ) (M : RandomTapeTM k s) (p : Polynomial ℕ), HaltsBy M X p.eval ∧
    ∀ n (x : X n), responses n x = responseLaw M n x.val (p.eval n)

/-- The asymptotic game is secure when the advantage of every uniform efficient
adversary is negligible in the security parameter, using the framework's existing
notion of a negligible advantage. The game supplies the advantage for each conditional
response law; the definition imposes no concrete time or query cap.

Source: [Wichs, *Graduate Cryptography, Lecture 4*
(§4, p. 4, and Definition 4, pp. 5–6)][wichs2015lecture4] defines negligible functions
and uses negligible success against every such machine in the one-way experiment.
The use of a general advantage function is derived here. -/
def UniformlySecure (X : ℕ → Set (List Bool))
    (advantageAt : (n : ℕ) → (X n → PMF (List Bool)) → ℝ) : Prop :=
  AsymptoticallySecure advantageAt (IsUniformFamily X)

lemma uniformlySecure_iff (X : ℕ → Set (List Bool))
    (advantageAt : (n : ℕ) → (X n → PMF (List Bool)) → ℝ) :
    UniformlySecure X advantageAt ↔
      ∀ (k s : ℕ) (M : RandomTapeTM k s) (p : Polynomial ℕ),
        HaltsBy M X p.eval → NegligibleAdv (fun n =>
          advantageAt n (fun x => responseLaw M n x.val (p.eval n))) := by
  constructor
  · intro h k s M p hp
    exact h _ ⟨k, s, M, p, hp, fun _ _ => rfl⟩
  · intro h responses hresp
    obtain ⟨k, s, M, p, hp, hrs⟩ := hresp
    have hEq (n : ℕ) : responses n = fun x => responseLaw M n x.val (p.eval n) :=
      funext (hrs n)
    simpa only [hEq] using h k s M p hp

end Cslib.Crypto.Framework.EfficientAdversary
