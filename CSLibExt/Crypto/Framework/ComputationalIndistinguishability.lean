/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTape
public import CSLibExt.Crypto.Framework.Advantage
public import CSLibExt.Crypto.Framework.Asymptotic
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Computational indistinguishability of distribution ensembles

A distribution ensemble is a family `X : ℕ → PMF (List Bool)` of distributions on binary words,
indexed by the security parameter. Two ensembles are computationally indistinguishable when no
uniform probabilistic polynomial-time machine, reading the security parameter in unary together
with a sample, tells them apart by more than a negligible advantage. Neither ensemble has to be
efficiently samplable.

The distinguisher is a random-tape machine
(`Cslib.Turing.RandomTapeTM`, with `Cslib.Turing.RandomTapeTM.IsPPT` for the polynomial time
bound), its answer is the bit `distinguisherBit`, its advantage is the framework's `advantage`,
and negligibility is `NegligibleAdv`, which reuses `Cslib.Complexity.Classes.Negligible`.

## Main results

* `ComputationallyIndistinguishable`: the relation `X ≈c Y`.
* `ComputationallyIndistinguishable.refl`, `.symm`, `.trans` and `.equivalence`: it is an
  equivalence relation.
* `ComputationallyIndistinguishable.chain`: it passes along a finite chain of ensembles, by the
  triangle inequality for advantages.
* `distinguisherInput_inj`: the word the distinguisher reads determines the security parameter
  and the sample.

## References

* Oded Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge University
  Press, 2001, Definition 3.2.2 (computational indistinguishability of ensembles).
* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  §3.11 and §2.2 (distinguishing advantage and negligible functions).
-/

@[expose] public section

namespace Cslib.Crypto.Framework

open Cslib.Turing

/-- **The word a distinguisher reads.** The security parameter `n` in unary, as `n` ones
terminated by a zero, followed by the sample `w`. The terminating zero makes the encoding
unambiguous (`distinguisherInput_inj`), so a machine can read both parts, and the `n` leading
symbols let its running time be polynomial in the security parameter even for short samples.

Source: derived here, for the input `(1^n, w)` of Oded Goldreich, *Foundations of Cryptography,
Volume 1: Basic Tools*, Cambridge University Press, 2001, Definition 3.2.2. -/
def distinguisherInput (n : ℕ) (w : List Bool) : List Bool :=
  List.replicate n true ++ false :: w

/-- **The input encoding is unambiguous.** The word `1^n 0 w` determines the security parameter
`n` and the sample `w`.

Source: derived here. -/
theorem distinguisherInput_inj {n n' : ℕ} {w w' : List Bool}
    (h : distinguisherInput n w = distinguisherInput n' w') : n = n' ∧ w = w' := by
  induction n generalizing n' with
  | zero =>
    cases n' with
    | zero => simpa [distinguisherInput] using h
    | succ m => simp [distinguisherInput, List.replicate_succ] at h
  | succ m ih =>
    cases n' with
    | zero => simp [distinguisherInput, List.replicate_succ] at h
    | succ m' =>
      obtain ⟨hm, hw⟩ := ih (by simpa [distinguisherInput, List.replicate_succ] using h)
      exact ⟨by omega, hw⟩

/-- **The bit a distinguisher returns.** A probabilistic polynomial-time machine `M` reads the
security parameter `n` and a sample drawn from `X`, and its output word is read as the bit `1`
exactly when it is the one-symbol word `[true]`.

Source: derived here, for the distinguisher output of Oded Goldreich, *Foundations of
Cryptography, Volume 1: Basic Tools*, Cambridge University Press, 2001, Definition 3.2.2. -/
noncomputable def distinguisherBit {k s : ℕ} (M : RandomTapeTM k s) (h : M.IsPPT) (n : ℕ)
    (X : PMF (List Bool)) : PMF Bool :=
  (X.bind fun w => M.outputLaw h (distinguisherInput n w)).map fun y => decide (y = [true])

/-- **The distinguishing advantage of a machine between two ensembles** at the security
parameter `n`: the absolute difference of the probabilities that it answers `1` on a sample from
`X n` and on a sample from `Y n`.

Source: Oded Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge
University Press, 2001, Definition 3.2.2. -/
noncomputable def distinguisherGap {k s : ℕ} (M : RandomTapeTM k s) (h : M.IsPPT)
    (X Y : ℕ → PMF (List Bool)) (n : ℕ) : ℝ :=
  advantage (distinguisherBit M h n (X n)) (distinguisherBit M h n (Y n))

/-- **Computational indistinguishability of distribution ensembles.** Two ensembles `X` and `Y`
of distributions on binary words are computationally indistinguishable when every uniform
probabilistic polynomial-time machine, reading the security parameter in unary together with a
sample, has negligible distinguishing advantage between them. Neither ensemble is required to be
efficiently samplable.

Source: Oded Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge
University Press, 2001, Definition 3.2.2; Dan Boneh and Victor Shoup, *A Graduate Course in
Applied Cryptography*, version 0.6, 2023, §3.11. -/
def ComputationallyIndistinguishable (X Y : ℕ → PMF (List Bool)) : Prop :=
  ∀ (k s : ℕ) (M : RandomTapeTM k s) (h : M.IsPPT), NegligibleAdv (distinguisherGap M h X Y)

@[inherit_doc] scoped infix:50 " ≈c " => ComputationallyIndistinguishable

/-- **Reflexivity.** Every ensemble is computationally indistinguishable from itself: each
machine has advantage zero between an ensemble and itself.

Source: Oded Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge
University Press, 2001, Definition 3.2.2. -/
@[refl]
theorem ComputationallyIndistinguishable.refl (X : ℕ → PMF (List Bool)) : X ≈c X :=
  fun _ _ _ _ => negligibleAdv_zero.mono fun _ => le_of_eq (by simp [distinguisherGap, advantage])

/-- **Symmetry.** The relation is symmetric, since the distinguishing advantage is.

Source: Oded Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge
University Press, 2001, Definition 3.2.2. -/
theorem ComputationallyIndistinguishable.symm {X Y : ℕ → PMF (List Bool)} (hXY : X ≈c Y) :
    Y ≈c X :=
  fun k s M h => (hXY k s M h).mono fun _ => le_of_eq (advantage_comm _ _)

/-- **Transitivity.** The relation is transitive: by the triangle inequality for advantages, a
machine's advantage between `X` and `Z` is at most the sum of its advantages between `X` and `Y`
and between `Y` and `Z`, and a sum of two negligible advantages is negligible.

Source: Oded Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge
University Press, 2001, Definition 3.2.2 and the triangle inequality of its §3.2. -/
theorem ComputationallyIndistinguishable.trans {X Y Z : ℕ → PMF (List Bool)} (hXY : X ≈c Y)
    (hYZ : Y ≈c Z) : X ≈c Z :=
  fun k s M h => ((hXY k s M h).add (hYZ k s M h)).mono fun _ => advantage_triangle _ _ _

/-- **Computational indistinguishability is an equivalence relation.**

Source: Oded Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge
University Press, 2001, Definition 3.2.2. -/
theorem ComputationallyIndistinguishable.equivalence :
    Equivalence ComputationallyIndistinguishable :=
  ⟨ComputationallyIndistinguishable.refl, ComputationallyIndistinguishable.symm,
    ComputationallyIndistinguishable.trans⟩

/-- **Along a finite chain.** If each ensemble of a chain `F 0, F 1, …, F m` of fixed length is
computationally indistinguishable from the next, then the first is computationally
indistinguishable from the last. The chain's length is fixed, not a function of the security
parameter.

Source: Oded Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge
University Press, 2001, §3.2 (the triangle inequality along a fixed number of hybrids). -/
theorem ComputationallyIndistinguishable.chain {F : ℕ → ℕ → PMF (List Bool)} {m : ℕ}
    (h : ∀ i < m, F i ≈c F (i + 1)) : F 0 ≈c F m := by
  induction m with
  | zero => exact .refl _
  | succ m ih =>
    exact (ih fun i hi => h i (hi.trans (Nat.lt_succ_self m))).trans (h m (Nat.lt_succ_self m))

end Cslib.Crypto.Framework
