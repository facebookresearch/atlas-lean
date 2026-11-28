/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.Basic

/-!
# Finite-trace, pairwise-policy variant of the Bell–LaPadula basic security theorem

A state records current accesses, discretionary permissions, subject clearances and current
levels, and object classifications. Levels are partially ordered by dominance. Security
requires that every observation be within the subject's clearance, every access be permitted
by the matrix, and for each untrusted subject every object it alters dominate every object it
observes at the same time. We use the pairwise $*$-property from the exposition, not the
refinement that compares each access to the subject's current level. `State` records current
levels but does not enforce the report's bound `currentLevel s ≤ clearance s`; these security
conditions do not inspect the current level. No object hierarchy is needed.

Actions are request–decision labelled transitions of `W` from states reachable by a finite run
from the initial state, whether or not those runs extend indefinitely. All states reachable on
such runs are secure exactly when the initial state is secure and each such action adds only
accesses valid in the resulting state and removes every old access invalid there. Both tests
use the resulting levels, permissions and simultaneously active accesses.

## References

* D. E. Bell and L. J. La Padula, *Secure Computer System: Unified Exposition and Multics
  Interpretation*, MITRE report MTR-2997 Rev. 1, March 1976. The pairwise $*$-condition is
  from §II, p. 17. The preservation argument follows the Appendix, Theorems A1–A3 and
  Corollary A1 (pp. 88–94); see also Corollary A2 (p. 95) for rule preservation. Corollary A1
  uses subject current levels via Theorem A2's refinement. Its actions occur on appearances of
  the system indexed by all positive times (Table I and the definition of an action on p. 88),
  not on arbitrary finite runs.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Security.AccessControl.BellLaPadula

/-- **Bell–LaPadula state.** The set $b$ records triples (subject, object, attribute),
$M(s,o)$ is the set of attributes permitted for subject $s$ and object $o$, and the level
function gives each subject a clearance and current level and each object a classification.
No inequality between the current level and clearance is imposed by the state type. -/
structure State (Subject Object Attribute Level : Type*) where
  /-- The current access set $b$. -/
  accesses : Set (Subject × Object × Attribute)
  /-- The permission matrix $M$. -/
  matrix : Subject → Object → Set Attribute
  /-- The maximum security level of a subject. -/
  clearance : Subject → Level
  /-- The current security level of a subject. -/
  currentLevel : Subject → Level
  /-- The security level of an object. -/
  classification : Object → Level

variable {Subject Object Attribute Level Request Decision : Type*} [PartialOrder Level]

/-- **Validity of an access relative to a state.** For a triple $(s,o,a)$, the classification
of $o$ must be at most the clearance of $s$ if $a$ involves observation, and $a$ must belong
to $M(s,o)$. If $s$ is untrusted, the classification of $o$ must be at most that of every
object $s$ currently alters when $a$ involves observation, and at least that of every
object $s$ currently observes when $a$ involves alteration. An attribute can involve both
observation and alteration. The test does not require $(s,o,a)$ itself to be current. -/
def AccessOK (observes alters : Set Attribute) (trusted : Set Subject)
    (z : State Subject Object Attribute Level) : Subject × Object × Attribute → Prop
  | (s, o, a) =>
    (a ∈ observes → z.classification o ≤ z.clearance s) ∧
    a ∈ z.matrix s o ∧
    (s ∉ trusted →
      (a ∈ observes → ∀ p b, (s, p, b) ∈ z.accesses → b ∈ alters →
        z.classification o ≤ z.classification p) ∧
      (a ∈ alters → ∀ p b, (s, p, b) ∈ z.accesses → b ∈ observes →
        z.classification p ≤ z.classification o))

/-- **Secure state.** A state satisfies simple security, the pairwise $*$-property and
discretionary security when every current access passes `AccessOK`. The empty access set is
secure, and trust exempts subjects only from the $*$-property. -/
def Secure (observes alters : Set Attribute) (trusted : Set Subject)
    (z : State Subject Object Attribute Level) : Prop :=
  ∀ x ∈ z.accesses, AccessOK observes alters trusted z x

variable {observes alters : Set Attribute} {trusted : Set Subject}
  {z : State Subject Object Attribute Level}

/-- **Access validity criterion.** A triple $(s,o,a)$ is valid exactly when $a$ is permitted
by the matrix, observation is within clearance, and for an untrusted subject the classification
of $o$ is at most that of every simultaneously altered object if $a$ observes and at least
that of every simultaneously observed object if $a$ alters. -/
lemma accessOK_iff {s : Subject} {o : Object} {a : Attribute} :
    AccessOK observes alters trusted z (s, o, a) ↔
      (a ∈ observes → z.classification o ≤ z.clearance s) ∧
      a ∈ z.matrix s o ∧
      (s ∉ trusted →
        (a ∈ observes → ∀ p b, (s, p, b) ∈ z.accesses → b ∈ alters →
          z.classification o ≤ z.classification p) ∧
        (a ∈ alters → ∀ p b, (s, p, b) ∈ z.accesses → b ∈ observes →
          z.classification p ≤ z.classification o)) :=
  Iff.rfl

/-- **State security criterion.** A state is secure exactly when each triple in its current
access set passes the access validity test for that state. -/
lemma secure_iff :
    Secure observes alters trusted z ↔ ∀ x ∈ z.accesses, AccessOK observes alters trusted z x :=
  Iff.rfl

/-- **Finite-trace, pairwise-policy variant of the Bell–LaPadula basic security theorem.**
Take partially ordered levels, sets of observing and altering attributes, a fixed set of trusted
subjects, and a request–decision labelled transition system $W$ on Bell–LaPadula states. Every
state reachable from $z_0$ by a finite trace (including the empty trace) is secure if and only if
$z_0$ is secure and, for each step $z \to z'$ of $W$ whose source $z$ is reachable from $z_0$:

* every triple in $b' \setminus b$ is valid in $z'$;
* every triple in $b$ that is invalid relative to $z'$ is absent from $b'$.

Validity uses the resulting clearance for observations, the resulting permission matrix for
all accesses, and the resulting classifications and current access set for the pairwise
$*$-property on untrusted subjects. In particular, a secure initial state and preservation of
security by every rule suffice for system security, by `LTS.mtrInv_of_trInv`.

Source: D. E. Bell and L. J. La Padula, *Secure Computer System: Unified Exposition and Multics
Interpretation*, §II, p. 17, for the pairwise condition; Appendix, Theorems A1–A3 and Corollary
A1 (pp. 88–94), for the preservation argument, and Corollary A2 (p. 95) for rule preservation.
Corollary A1 uses subject current levels via Theorem A2's refinement, and its actions occur on
appearances of the system indexed by all positive times (Table I and the definition of an
action on p. 88), not on arbitrary finite runs. -/
theorem basicSecurity (observes alters : Set Attribute) (trusted : Set Subject)
    (W : LTS (State Subject Object Attribute Level) (Request × Decision))
    (z₀ : State Subject Object Attribute Level) :
    (∀ z, W.CanReach z₀ z → Secure observes alters trusted z) ↔
      Secure observes alters trusted z₀ ∧
        ∀ z label z', W.CanReach z₀ z → W.Tr z label z' →
          (∀ x ∈ z'.accesses \ z.accesses, AccessOK observes alters trusted z' x) ∧
          (∀ x ∈ z.accesses, ¬ AccessOK observes alters trusted z' x → x ∉ z'.accesses) := by
  constructor
  · intro hsecure
    refine ⟨hsecure z₀ (LTS.CanReach.refl W z₀), ?_⟩
    intro z label z' hz htr
    have hpost := hsecure z' (hz.trans ⟨[label], LTS.MTr.single W htr⟩)
    exact ⟨fun x hx => hpost x hx.1, fun x _ hbad hx => hbad (hpost x hx)⟩
  · rintro ⟨hinit, hstep⟩ z ⟨labels, htrace⟩
    classical
    have hinv : W.TrInv (fun t => W.CanReach z₀ t ∧ Secure observes alters trusted t) := by
      intro s label t htr hs
      obtain ⟨hadd, hremove⟩ := hstep s label t hs.1 htr
      refine ⟨hs.1.trans ⟨[label], LTS.MTr.single W htr⟩, ?_⟩
      intro x hx
      by_cases hold : x ∈ s.accesses
      · by_contra hbad
        exact hremove x hold hbad hx
      · exact hadd x ⟨hx, hold⟩
    exact (LTS.mtrInv_of_trInv hinv z₀ labels z htrace ⟨LTS.CanReach.refl W z₀, hinit⟩).2

end Cslib.Security.AccessControl.BellLaPadula
