/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTape
public import CSLibExt.Crypto.Framework.Asymptotic
public import MathlibExt.Computability.Complexity

/-!
# Security against adversaries with advice

An adversary with advice is a probabilistic polynomial-time machine together with a sequence of
advice strings whose lengths are bounded by a polynomial in the security parameter. At the
parameter `n` it reads the parameter in unary, the advice string for `n`, and the word the
experiment sends it, and its behaviour is the law of its output word
(`adviceBehaviour`). A security game scores such a behaviour at each parameter, and it is
nonuniformly secure when every adversary with advice has negligible advantage
(`NonuniformlySecure`); uniform security (`UniformlySecure`) scores the machines that read no
advice; both are `Cslib.Crypto.Framework.AsymptoticallySecure` for the class of adversaries
concerned. Nonuniform security implies uniform security
(`UniformlySecure.of_nonuniformlySecure`), since the empty advice is bounded by a polynomial.

The machine is a `Cslib.Turing.RandomTapeTM` that `Cslib.Turing.RandomTapeTM.IsPPT` makes
polynomial-time, and "negligible" is `Cslib.Crypto.Framework.NegligibleAdv`.

## References

* O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge University
  Press, 2001.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, Chapter 6, "Turing machines that take advice".
-/

@[expose] public section

open Cslib.Turing MetaMathlibExt.BitstringEncoding

namespace Cslib.Crypto.Framework

/-- **What an adversary with advice reads.** At the security parameter `n`, with advice string
`a` and the word `x` the experiment sends, the machine reads the bitstring encoding of
`(1ⁿ, a, x)`: the security parameter in unary, the advice and the experiment's word.

Source: O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge
University Press, 2001; S. Arora and B. Barak, *Computational Complexity: A Modern
Approach*, Cambridge University Press, 2009, Chapter 6, "Turing machines that take
advice". -/
def adviceInput (n : ℕ) (a x : List Bool) : List Bool :=
  bitEncode (List.replicate n true, a, x)

/-- **The behaviour of a machine with advice at one security parameter.** The map sending the
word the experiment provides to the law of the machine's output word, the machine reading the
security parameter in unary and the advice string for that parameter.

Source: O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge
University Press, 2001; S. Arora and B. Barak, *Computational Complexity: A Modern
Approach*, Cambridge University Press, 2009, Chapter 6, "Turing machines that take
advice". -/
noncomputable def adviceBehaviour {k s : ℕ} {P : RandomTapeTM k s} (hP : P.IsPPT)
    (α : ℕ → List Bool) (n : ℕ) : List Bool → PMF (List Bool) :=
  fun x => P.outputLaw hP (adviceInput n (α n) x)

/-- **Behaviours of an adversary with advice.** A family of behaviours, one at each security
parameter, is that of an adversary with advice when some probabilistic polynomial-time machine
and some advice sequence whose lengths are bounded by a polynomial produce it.

Source: O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge
University Press, 2001; S. Arora and B. Barak, *Computational Complexity: A Modern
Approach*, Cambridge University Press, 2009, Chapter 6, "Turing machines that take
advice". -/
def HasAdviceAdversary (B : ℕ → List Bool → PMF (List Bool)) : Prop :=
  ∃ (k s : ℕ) (P : RandomTapeTM k s) (hP : P.IsPPT) (p : Polynomial ℕ) (α : ℕ → List Bool),
    (∀ n, (α n).length ≤ p.eval n) ∧ B = adviceBehaviour hP α

/-- **Behaviours of an adversary without advice.** The same with the empty advice at every
security parameter: a probabilistic polynomial-time machine reading only the parameter in unary
and the experiment's word.

Source: O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge
University Press, 2001; S. Arora and B. Barak, *Computational Complexity: A Modern
Approach*, Cambridge University Press, 2009, Chapter 6, "Turing machines that take
advice". -/
def HasUniformAdversary (B : ℕ → List Bool → PMF (List Bool)) : Prop :=
  ∃ (k s : ℕ) (P : RandomTapeTM k s) (hP : P.IsPPT), B = adviceBehaviour hP fun _ => []

/-- **Nonuniform security of a security game.** The game scores a behaviour at each security
parameter, and it is nonuniformly secure when the advantage of every adversary with advice is
negligible: `AsymptoticallySecure` for the adversaries with advice.

Source: O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge
University Press, 2001; S. Arora and B. Barak, *Computational Complexity: A Modern
Approach*, Cambridge University Press, 2009, Chapter 6, "Turing machines that take
advice". -/
def NonuniformlySecure (game : ℕ → (List Bool → PMF (List Bool)) → ℝ) : Prop :=
  AsymptoticallySecure game HasAdviceAdversary

/-- **Uniform security of a security game.** The advantage of every probabilistic
polynomial-time adversary that reads no advice is negligible: `AsymptoticallySecure` for the
adversaries without advice.

Source: O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge
University Press, 2001; S. Arora and B. Barak, *Computational Complexity: A Modern
Approach*, Cambridge University Press, 2009, Chapter 6, "Turing machines that take
advice". -/
def UniformlySecure (game : ℕ → (List Bool → PMF (List Bool)) → ℝ) : Prop :=
  AsymptoticallySecure game HasUniformAdversary

/-- **An adversary without advice is one with advice.** The empty advice at every security
parameter has length bounded by the zero polynomial.

Source: derived here. -/
theorem HasUniformAdversary.hasAdviceAdversary {B : ℕ → List Bool → PMF (List Bool)}
    (h : HasUniformAdversary B) : HasAdviceAdversary B := by
  obtain ⟨k, s, P, hP, hB⟩ := h
  exact ⟨k, s, P, hP, 0, fun _ => [], fun _ => by simp, hB⟩

/-- **Nonuniform security implies uniform security.** An adversary that reads no advice is an
adversary with advice, so a game secure against every adversary with advice is secure against
every adversary without.

Source: O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge
University Press, 2001; S. Arora and B. Barak, *Computational Complexity: A Modern
Approach*, Cambridge University Press, 2009, Chapter 6, "Turing machines that take
advice". -/
theorem UniformlySecure.of_nonuniformlySecure
    {game : ℕ → (List Bool → PMF (List Bool)) → ℝ} (h : NonuniformlySecure game) :
    UniformlySecure game :=
  fun _ hB => h _ hB.hasAdviceAdversary

end Cslib.Crypto.Framework
