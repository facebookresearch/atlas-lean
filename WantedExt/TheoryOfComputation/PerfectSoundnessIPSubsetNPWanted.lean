/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Interactive proofs with perfect soundness are in NP

Source:
O. Goldreich, "Computational Complexity: A Conceptual Perspective",
Cambridge University Press, 2008, Section 9.1.2, Proposition 9.2.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Classes

@[expose] public section

namespace Cslib.PerfectSoundnessIPSubsetNPWanted

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-!
# Interactive proofs with perfect soundness are in NP

A language with an interactive proof whose verifier runs in probabilistic
polynomial time, which some prover makes accept every member input with
probability one (perfect completeness) and which accepts no non-member input
with positive probability against any prover (perfect soundness), lies in `NP`:
an accepting transcript together with the verifier's accepting coin sequence is
a polynomial-length certificate, checked by rerunning the verifier on those
coins and messages.
-/

/-- **Interactive proofs with perfect completeness and perfect soundness.** A decision
problem $L$ is in this class when there are polynomials $s$, $r$ and $q$ with
natural-number coefficients and polynomial-time functions $V_{\mathrm{msg}}$ (the
verifier's message function) and $V_{\mathrm{dec}}$ (its decision function) with the
following property. For a bitstring $x$, a prover $P$ (an arbitrary function from
transcripts to bitstrings) and a coin string $c$, let $G(P, c)$ be the outcome of the
shared interactive-proof game `IPGame` with message length cap $q(|x|)$, verifier
$V_{\mathrm{msg}}$ and $V_{\mathrm{dec}}$, prover $P$, input $x$, coins $c$, $r(|x|)$ rounds
and the empty initial transcript. Then for every bitstring $x$: if $L(x)$ is true, some
prover $P$ makes $G(P, c)$ true for every coin string $c \in \{0,1\}^{s(|x|)}$
(perfect completeness); and if $L(x)$ is false, every prover $P$ makes $G(P, c)$ true
for no coin string $c \in \{0,1\}^{s(|x|)}$ (perfect soundness).

This is the perfect-completeness / perfect-soundness variant of interactive proofs. It
differs from the bounded-error class `IP` (completeness at least $2/3$, soundness at most
$1/3$), which equals `PSPACE`. -/
def PerfectSoundnessIP : DecisionComplexityClass :=
  {L | ∃ s r q : Polynomial ℕ,
    ∃ Vmsg : List Bool × List Bool × List (List Bool) → List Bool,
    ∃ Vdec : List Bool × List Bool × List (List Bool) → Bool,
    IsPolyTime Vmsg ∧ IsPolyTime Vdec ∧
    ∀ x,
      (L x = true →
        ∃ P : List (List Bool) → List Bool,
          ∀ coins : Fin (s.eval x.length) → Bool,
            IPGame (q.eval x.length) Vmsg Vdec P x (List.ofFn coins)
              (r.eval x.length) [] = true) ∧
      (L x = false →
        ∀ P : List (List Bool) → List Bool,
          Set.ncard {coins : Fin (s.eval x.length) → Bool |
            IPGame (q.eval x.length) Vmsg Vdec P x (List.ofFn coins)
              (r.eval x.length) [] = true} = 0)}

/-- **Interactive proofs with perfect soundness are in NP.** Let $L$ have an interactive
proof whose verifier runs in probabilistic polynomial time, which some prover makes accept
every $x \in L$ with probability one (perfect completeness) and which accepts no
$x \notin L$ with positive probability against any prover (perfect soundness). Then
$L \in \mathrm{NP}$: for $x \in L$ some transcript of polynomially many messages together
with the verifier's coin sequence leads to acceptance, a polynomial-length certificate
checked by rerunning the verifier on those coins and messages, while for $x \notin L$ no
such accepting transcript exists by perfect soundness.

Source: O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge
University Press, 2008, Section 9.1.2, Proposition 9.2. -/
public theorem_wanted perfect_soundness_ip_subset_np :
    PerfectSoundnessIP ⊆ NP

end Cslib.PerfectSoundnessIPSubsetNPWanted
