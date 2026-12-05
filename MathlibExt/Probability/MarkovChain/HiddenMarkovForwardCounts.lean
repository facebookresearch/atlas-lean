/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Forward-only expected counts for hidden Markov models with start and end states

Miklós and Meyer (*A linear memory algorithm for Baum-Welch training*, BMC Bioinformatics 6
(2005) 231) compute the expected number of uses of each transition and each emission, which a
Baum-Welch iteration needs, in one forward scan along the sequence, without backward
probabilities. This module states their hidden Markov models with a start and an end state and
proves the recursions.

A model `h : StartEndHMM S O R` has states `S`, letters `O`, a start state `h.start`, an end
state `h.stop`, transition weights `h.trans i j` and emission weights `h.emit i y` in a
commutative semiring `R` (probabilities in `ℝ` in the source). The letters are `x : ℕ → O`, read
as $x_1, x_2, \dots$: the value `x 0` is not used. A state path for $x_1, \dots, x_k$ is
$z = (z_0, \dots, z_k)$ with $z_0$ the start state, of weight
$\prod_{r=1}^{k} T_{z_{r-1}, z_r} E_{z_r}(x_r)$; a complete state path for $x_1, \dots, x_L$ also
has $z_{L+1}$ the end state, entered by a last transition that reads no letter.

Main definitions and results, for a finite set of states and no other hypothesis:

* `forwardProb`, `transPathSum`, `emitPathSum`: the forward values $f(X_k, l)$ and the
  weighted path sums $t_{i,j}(X_k, l)$ and $e_i(y, X_k, l)$ over state paths ending in $l$ at
  position $k$, weighted by their number of $i \to j$ transitions, or of readings of $y$ in $i$;
  `seqProb`, `seqTransPathSum`, `seqEmitPathSum`: $P(X)$, $t_{i,j}(X)$ and $e_i(y, X)$.
* `forwardProb_zero`, `forwardProb_succ`, `transPathSum_zero`, `transPathSum_succ`,
  `seqProb_eq_sum_forwardProb`, `seqTransPathSum_eq`: the initialisation, recursion and
  termination of Theorem 1, collected in `forward_only_transition_count_recursion`;
  `emitPathSum_zero`, `emitPathSum_succ`, `seqEmitPathSum_eq`: the same for emissions
  (Theorem 2), with the added term $[m = i,\ x_{k+1} = y]\, f(X_{k+1}, i)$.
* `transSweep`, `emitSweep` with `transFinish`, `emitFinish`: the algorithms as one forward
  sweep that keeps a single slice of values per position; `transFinish_transSweep`,
  `emitFinish_emitSweep`: **the sweeps compute $P(X)$, $t_{i,j}(X)$ and $e_i(y, X)$**.
* `baumWelchTrans`, `baumWelchEmit`: the Baum-Welch updates of Eqs. (1) and (2) over a finite
  family of training sequences; `baumWelchTrans_eq_sweep`, `baumWelchEmit_eq_sweep`: they are
  computed from the sweeps alone.

The memory and time bounds of the source are not formalized. The hidden Markov models of
`CSLibExt/MachineLearning/Sequence/HiddenMarkov.lean` have initial weights instead of a start
state and no end state, and `CSLibExt/MachineLearning/Sequence/BaumWelchSingleSweep.lean`
treats the single-sweep counts of Churbanov and Winters-Hilt for them.

## References

* I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", *BMC
  Bioinformatics* 6 (2005) 231, Methods and results, Eqs. (1)–(7) and Theorems 1 and 2.
  https://doi.org/10.1186/1471-2105-6-231
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.HiddenMarkovForwardCounts

/-- **Hidden Markov model with start and end states.** A hidden Markov model with a set of states
$S$, an alphabet $O$ and weights in $R$ consists of a start state and an end state in $S$, a
transition weight $T_{i,j} \in R$ from each state $i$ to each state $j$, and an emission weight
$E_i(y) \in R$ for each state $i$ and letter $y$.

No normalization of the weights and no condition on the start and end states is required; the
source takes the weights to be transition probabilities $T_{i,j}$ and emission probabilities
$E_i(y)$ in $\mathbb{R}$.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, subsections "Baum-Welch training" and
"Baum-Welch training using the forward and backward algorithm" (the Start and End states). -/
structure StartEndHMM (S O R : Type*) where
  /-- The start state. -/
  start : S
  /-- The end state. -/
  stop : S
  /-- The weight of a transition from the first state to the second. -/
  trans : S → S → R
  /-- The weight of emitting a letter from a state. -/
  emit : S → O → R

namespace StartEndHMM

variable {S O R : Type*}

/-! ## Counts along a state path -/

section Counts

variable [DecidableEq S]

/-- **Number of transitions between two states along a state path.** For states $i, j$,
$k \in \mathbb{N}$ and a state path $z = (z_0, \dots, z_k)$, the number of $i \to j$
transitions of $z$ is

$$n_{i,j}(z) = \sum_{r=1}^{k} [z_{r-1} = i \wedge z_r = j].$$

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", the number of $i \to j$ transitions of a state path in Theorem 1. -/
def transCount (i j : S) (k : ℕ) (z : Fin (k + 1) → S) : ℕ :=
  ∑ r : Fin k, if z r.castSucc = i ∧ z r.succ = j then 1 else 0

/-- **Number of readings of a letter in a state along a state path.** For letters
$x_1, x_2, \dots$ (the value `x 0` is not used), a state $i$, a letter $y$, $k \in \mathbb{N}$ and
a state path $z = (z_0, \dots, z_k)$, the number of times $i$ reads $y$ along $z$ is

$$c_{i,y}(z) = \sum_{r=1}^{k} [z_r = i \wedge x_r = y].$$

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", the number of times state $i$ reads letter $y$ before Theorem 2. -/
def emitCount [DecidableEq O] (x : ℕ → O) (i : S) (y : O) (k : ℕ) (z : Fin (k + 1) → S) : ℕ :=
  ∑ r : Fin k, if z r.succ = i ∧ x ((r : ℕ) + 1) = y then 1 else 0

private theorem transCount_snoc (i j : S) (k : ℕ) (z : Fin (k + 1) → S) (s : S) :
    transCount i j (k + 1) (Fin.snoc z s) =
      transCount i j k z + if z (Fin.last k) = i ∧ s = j then 1 else 0 := by
  simp only [transCount, Fin.sum_univ_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc,
    Fin.succ_last, Fin.snoc_last]

private theorem emitCount_snoc [DecidableEq O] (x : ℕ → O) (i : S) (y : O) (k : ℕ)
    (z : Fin (k + 1) → S) (s : S) :
    emitCount x i y (k + 1) (Fin.snoc z s) =
      emitCount x i y k z + if s = i ∧ x (k + 1) = y then 1 else 0 := by
  simp only [emitCount, Fin.sum_univ_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc,
    Fin.val_castSucc, Fin.succ_last, Fin.snoc_last, Fin.val_last]

end Counts

/-! ## Path weights and path sums -/

section Paths

variable [CommSemiring R] (h : StartEndHMM S O R) (x : ℕ → O)

/-- **Weight of a state path for the first letters.** For a hidden Markov model with transition
weights $T$ and emission weights $E$ in a commutative semiring, letters $x_1, x_2, \dots$ (the value
`x 0` is not used), $k \in \mathbb{N}$ and a state path $z = (z_0, \dots, z_k)$, the weight of $z$
for $x_1, \dots, x_k$ is

$$p_k(z) = \prod_{r=1}^{k} T_{z_{r-1}, z_r}\, E_{z_r}(x_r),$$

the empty product $1$ for $k = 0$.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training", the probabilities of
the state paths whose sum is the forward probability $f(X_k, i)$. -/
def pathProb (k : ℕ) (z : Fin (k + 1) → S) : R :=
  ∏ r : Fin k, h.trans (z r.castSucc) (z r.succ) * h.emit (z r.succ) (x ((r : ℕ) + 1))

/-- **Weight of a complete state path.** For a hidden Markov model with transition weights $T$ and
emission weights $E$ in a commutative semiring, letters $x_1, x_2, \dots$ (the value `x 0` is not
used), $L \in \mathbb{N}$ and $z = (z_0, \dots, z_{L+1})$, the weight of $z$ as a complete state
path for $x_1, \dots, x_L$ is

$$p_L(z_0, \dots, z_L)\, T_{z_L, z_{L+1}},$$

where $p_L$ is `pathProb`: the last transition reads no letter.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the forward and
backward algorithm", the termination $P(X) = \sum_j f(X_L, j)\, T_{j,\mathrm{End}}$. -/
def completeProb (L : ℕ) (z : Fin (L + 1 + 1) → S) : R :=
  h.pathProb x L (Fin.init z) * h.trans (z (Fin.last L).castSucc) (z (Fin.last (L + 1)))

private theorem pathProb_snoc (k : ℕ) (z : Fin (k + 1) → S) (s : S) :
    h.pathProb x (k + 1) (Fin.snoc z s) =
      h.pathProb x k z * h.trans (z (Fin.last k)) s * h.emit s (x (k + 1)) := by
  rw [pathProb, Fin.prod_univ_castSucc, pathProb, mul_assoc]
  congr 1
  · refine Finset.prod_congr rfl fun r _ => ?_
    simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.val_castSucc]
  · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last]

private theorem completeProb_snoc (L : ℕ) (z : Fin (L + 1) → S) (s : S) :
    h.completeProb x L (Fin.snoc z s) = h.pathProb x L z * h.trans (z (Fin.last L)) s := by
  simp only [completeProb, Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last]

variable [Fintype S] [DecidableEq S]

/-- **Forward values of a hidden Markov model with start and end states.** For a hidden Markov model
with a finite set of states and weights in a commutative semiring, letters $x_1, x_2, \dots$ (the
value `x 0` is not used), $k \in \mathbb{N}$ and a state $l$, the forward value $f(X_k, l)$ (the
forward probability of the source) is the sum of the weights $p_k(z)$ over the state paths
$z = (z_0, \dots, z_k)$ with $z_0$ the start state and $z_k = l$.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training": $f(X_k, i)$ is the
sum of probabilities of all state paths that finish in state $i$ at sequence position $k$. -/
def forwardProb (k : ℕ) (l : S) : R :=
  ∑ z : Fin (k + 1) → S, if z 0 = h.start ∧ z (Fin.last k) = l then h.pathProb x k z else 0

/-- **Transition-count path sums ending in a state.** For a hidden Markov model with a finite set
of states and weights in a commutative semiring, letters $x_1, x_2, \dots$ (the value `x 0` is
not used), states $i, j, l$ and $k \in \mathbb{N}$,

$$t_{i,j}(X_k, l) = \sum_{z} p_k(z)\, n_{i,j}(z),$$

the sum running over the state paths $z = (z_0, \dots, z_k)$ with $z_0$ the start state and
$z_k = l$, where $n_{i,j}(z)$ is the number of $i \to j$ transitions of $z$ (`transCount`).

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", the definition of $t_{i,j}(X_k, l)$ before Theorem 1. -/
def transPathSum (i j : S) (k : ℕ) (l : S) : R :=
  ∑ z : Fin (k + 1) → S,
    if z 0 = h.start ∧ z (Fin.last k) = l then h.pathProb x k z * transCount i j k z else 0

/-- **Emission-count path sums ending in a state.** For a hidden Markov model with a finite set
of states and weights in a commutative semiring, letters $x_1, x_2, \dots$ (the value `x 0` is
not used), states $i, l$, a letter $y$ and $k \in \mathbb{N}$,

$$e_i(y, X_k, l) = \sum_{z} p_k(z)\, c_{i,y}(z),$$

the sum running over the state paths $z = (z_0, \dots, z_k)$ with $z_0$ the start state and
$z_k = l$, where $c_{i,y}(z)$ is the number of times $i$ reads $y$ along $z$ (`emitCount`).

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", the definition of $e_i(y, X_k, l)$ before Theorem 2. -/
def emitPathSum [DecidableEq O] (i : S) (y : O) (k : ℕ) (l : S) : R :=
  ∑ z : Fin (k + 1) → S,
    if z 0 = h.start ∧ z (Fin.last k) = l then h.pathProb x k z * emitCount x i y k z else 0

/-- **Total weight of a sequence under a hidden Markov model with start and end states.** For a
hidden Markov model with a finite set of states and weights in a commutative semiring, letters
$x_1, x_2, \dots$ (the value `x 0` is not used) and $L \in \mathbb{N}$, the total weight $P(X)$ of
$X = x_1 \cdots x_L$, in the notation of the source, is the sum of the weights (`completeProb`) of
the complete state paths $z = (z_0, \dots, z_{L+1})$ with $z_0$ the start state and $z_{L+1}$ the
end state.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training", the probability $P(X)$
of sequence $X$. -/
def seqProb (L : ℕ) : R :=
  ∑ z : Fin (L + 1 + 1) → S,
    if z 0 = h.start ∧ z (Fin.last (L + 1)) = h.stop then h.completeProb x L z else 0

/-- **Transition-count path sum of a sequence.** For a hidden Markov model with a finite set of
states and weights in a commutative semiring, letters $x_1, x_2, \dots$ (the value `x 0` is not
used), $L \in \mathbb{N}$ and states $i, j$, the value $t_{i,j}(X)$ for $X = x_1 \cdots x_L$ is

$$t_{i,j}(X) = \sum_{z} w(z)\, n_{i,j}(z),$$

the sum running over the complete state paths $z = (z_0, \dots, z_{L+1})$ with $z_0$ the start
state and $z_{L+1}$ the end state, where $w(z)$ is `completeProb` and $n_{i,j}(z)$ counts the
$i \to j$ transitions of $z$, the last one into the end state included.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm": $t_{i,j}(X)$ as the weighted sum of probabilities of state paths in Theorem 1. -/
def seqTransPathSum (L : ℕ) (i j : S) : R :=
  ∑ z : Fin (L + 1 + 1) → S, if z 0 = h.start ∧ z (Fin.last (L + 1)) = h.stop then
    h.completeProb x L z * transCount i j (L + 1) z else 0

/-- **Emission-count path sum of a sequence.** For a hidden Markov model with a finite set of states
and weights in a commutative semiring, letters $x_1, x_2, \dots$ (the value `x 0` is not used),
$L \in \mathbb{N}$, a state $i$ and a letter $y$, the value $e_i(y, X)$ for $X = x_1 \cdots x_L$ is

$$e_i(y, X) = \sum_{z} w(z)\, c_{i,y}(z_0, \dots, z_L),$$

the sum running over the complete state paths $z = (z_0, \dots, z_{L+1})$ with $z_0$ the start
state and $z_{L+1}$ the end state, where $w(z)$ is `completeProb` and $c_{i,y}$ counts the
readings of $y$ in $i$ at the positions $1, \dots, L$.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm": $e_i(y, X)$ as the weighted sum of probabilities of state paths in Theorem 2. -/
def seqEmitPathSum [DecidableEq O] (L : ℕ) (i : S) (y : O) : R :=
  ∑ z : Fin (L + 1 + 1) → S, if z 0 = h.start ∧ z (Fin.last (L + 1)) = h.stop then
    h.completeProb x L z * emitCount x i y L (Fin.init z) else 0

/-! ### Summation over the last state -/

omit [DecidableEq S] in
private theorem sum_snoc {M : Type*} [AddCommMonoid M] {t : ℕ}
    (f : (Fin (t + 1 + 1) → S) → M) :
    ∑ z, f z = ∑ z : Fin (t + 1) → S, ∑ s, f (Fin.snoc z s) := by
  rw [← (Fin.snocEquiv fun _ => S).sum_comp, Fintype.sum_prod_type_right]
  rfl

omit [CommSemiring R] [Fintype S] [DecidableEq S] in
private theorem snoc_zero {k : ℕ} (z : Fin (k + 1) → S) (s : S) :
    (Fin.snoc z s : Fin (k + 1 + 1) → S) 0 = z 0 := by
  simp

omit [CommSemiring R] in
private theorem sum_snoc_ite {M : Type*} [AddCommMonoid M] (k : ℕ) (a l : S)
    (G : (Fin (k + 1 + 1) → S) → M) :
    (∑ z : Fin (k + 1 + 1) → S, if z 0 = a ∧ z (Fin.last (k + 1)) = l then G z else 0) =
      ∑ z : Fin (k + 1) → S, if z 0 = a then G (Fin.snoc z l) else 0 := by
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [snoc_zero, Fin.snoc_last]
  split_ifs with hz <;> simp [hz]

private theorem sum_last_mul (k : ℕ) (a : S) (F : (Fin (k + 1) → S) → R) (c : S → R) :
    (∑ n, (∑ z : Fin (k + 1) → S, if z 0 = a ∧ z (Fin.last k) = n then F z else 0) * c n) =
      ∑ z : Fin (k + 1) → S, if z 0 = a then F z * c (z (Fin.last k)) else 0 := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with hz <;> simp [hz]

private theorem trans_step (i j m : S) (k : ℕ) (c : S → R) :
    (∑ z : Fin (k + 1) → S, if z 0 = h.start then
        h.pathProb x k z * c (z (Fin.last k)) *
          ((transCount i j k z : R) + if z (Fin.last k) = i ∧ m = j then 1 else 0) else 0) =
      ∑ n, h.transPathSum x i j k n * c n + if m = j then h.forwardProb x k i * c i else 0 := by
  have hs : ∀ z : Fin (k + 1) → S,
      (if z 0 = h.start then h.pathProb x k z * c (z (Fin.last k)) *
          ((transCount i j k z : R) + if z (Fin.last k) = i ∧ m = j then 1 else 0) else 0) =
        (if z 0 = h.start then
          h.pathProb x k z * (transCount i j k z : R) * c (z (Fin.last k)) else 0) +
          if m = j then
            (if z 0 = h.start ∧ z (Fin.last k) = i then h.pathProb x k z else 0) * c i
          else 0 := by
    intro z
    by_cases h0 : z 0 = h.start <;> by_cases hl : z (Fin.last k) = i <;>
      by_cases hm : m = j <;> simp [h0, hl, hm] <;> ring
  rw [Finset.sum_congr rfl fun z _ => hs z, Finset.sum_add_distrib]
  congr 1
  · simp only [transPathSum]
    rw [sum_last_mul]
  · by_cases hm : m = j
    · simp [hm, forwardProb, Finset.sum_mul]
    · simp [hm]

private theorem emit_step [DecidableEq O] (i : S) (y : O) (k : ℕ) (b : Prop) [Decidable b]
    (c : S → R) :
    (∑ z : Fin (k + 1) → S, if z 0 = h.start then
        h.pathProb x k z * c (z (Fin.last k)) *
          ((emitCount x i y k z : R) + if b then 1 else 0) else 0) =
      ∑ n, h.emitPathSum x i y k n * c n +
        if b then ∑ n, h.forwardProb x k n * c n else 0 := by
  have hs : ∀ z : Fin (k + 1) → S,
      (if z 0 = h.start then h.pathProb x k z * c (z (Fin.last k)) *
          ((emitCount x i y k z : R) + if b then 1 else 0) else 0) =
        (if z 0 = h.start then
          h.pathProb x k z * (emitCount x i y k z : R) * c (z (Fin.last k)) else 0) +
          if b then (if z 0 = h.start then h.pathProb x k z * c (z (Fin.last k)) else 0)
          else 0 := by
    intro z
    by_cases h0 : z 0 = h.start <;> by_cases hb : b <;> simp [h0, hb] <;> ring
  rw [Finset.sum_congr rfl fun z _ => hs z, Finset.sum_add_distrib]
  congr 1
  · simp only [emitPathSum]
    rw [sum_last_mul]
  · by_cases hb : b
    · simp only [hb, ↓reduceIte, forwardProb]
      rw [sum_last_mul]
    · simp [hb]

/-! ### Initialisation, recursion and termination -/

/-- **Initial forward values with a start state.** For a hidden Markov model with a finite set of
states and weights in a commutative semiring, letters $x_1, x_2, \dots$ and a state $m$,
$f(X_0, m) = [m = \mathrm{Start}]$: $1$ if $m$ is the start state and $0$ otherwise.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the forward and
backward algorithm", the initialisation of the forward algorithm, and Theorem 1. -/
theorem forwardProb_zero (m : S) : h.forwardProb x 0 m = if m = h.start then 1 else 0 := by
  rw [forwardProb, ← (Equiv.funUnique (Fin 1) S).symm.sum_comp, Finset.sum_eq_single m]
  · simp [pathProb]
  · intro b _ hb
    simp [hb]
  · simp

/-- **Forward recursion with a start state.** For a hidden Markov model with a finite set of
states, transition weights $T$ and emission weights $E$ in a commutative semiring, letters
$x_1, x_2, \dots$, $k \in \mathbb{N}$ and a state $m$,

$$f(X_{k+1}, m) = \sum_{n} f(X_k, n)\, T_{n,m}\, E_m(x_{k+1}).$$

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the forward and
backward algorithm", the recursion of the forward algorithm, and Theorem 1, Eq. (3). -/
theorem forwardProb_succ (k : ℕ) (m : S) :
    h.forwardProb x (k + 1) m = ∑ n, h.forwardProb x k n * h.trans n m * h.emit m (x (k + 1)) := by
  have e := sum_last_mul (k := k) h.start (h.pathProb x k)
    (fun n => h.trans n m * h.emit m (x (k + 1)))
  simp only [mul_assoc (h.forwardProb x k _)]
  rw [forwardProb, sum_snoc_ite]
  simp only [forwardProb]
  rw [e]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [pathProb_snoc, mul_assoc]

/-- **Initial transition-count path sums.** For a hidden Markov model with a finite set of states
and weights in a commutative semiring, letters $x_1, x_2, \dots$ and states $i, j, m$,
$t_{i,j}(X_0, m) = 0$.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Theorem 1, the initialisation. -/
theorem transPathSum_zero (i j m : S) : h.transPathSum x i j 0 m = 0 := by
  simp [transPathSum, transCount]

/-- **Forward recursion for transition-count path sums.** For a hidden Markov model with a finite
set of states, transition weights $T$ and emission weights $E$ in a commutative semiring,
letters $x_1, x_2, \dots$, states $i, j, m$ and $k \in \mathbb{N}$,

$$t_{i,j}(X_{k+1}, m) = \sum_{n} t_{i,j}(X_k, n)\, T_{n,m}\, E_m(x_{k+1}) +
  [m = j]\, f(X_k, i)\, T_{i,j}\, E_j(x_{k+1}).$$

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Theorem 1, Eq. (3), and its proof, Eqs. (5)–(6). -/
theorem transPathSum_succ (i j : S) (k : ℕ) (m : S) :
    h.transPathSum x i j (k + 1) m =
      ∑ n, h.transPathSum x i j k n * h.trans n m * h.emit m (x (k + 1)) +
        if m = j then h.forwardProb x k i * h.trans i j * h.emit j (x (k + 1)) else 0 := by
  have e := h.trans_step x i j m k (fun n => h.trans n m * h.emit m (x (k + 1)))
  rw [transPathSum, sum_snoc_ite]
  simp only [pathProb_snoc, transCount_snoc, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  convert e using 1
  · refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  · by_cases hm : m = j
    · subst hm
      simp [mul_assoc]
    · simp [hm, mul_assoc]

/-- **Termination of the forward algorithm with an end state.** For a hidden Markov model with a
finite set of states and transition weights $T$ in a commutative semiring, letters $x_1, x_2, \dots$
and $L \in \mathbb{N}$, the total weight of $X = x_1 \cdots x_L$ is

$$P(X) = \sum_{n} f(X_L, n)\, T_{n,\mathrm{End}}.$$

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the forward and
backward algorithm", the termination of the forward algorithm, and Theorem 1, Eq. (4). -/
theorem seqProb_eq_sum_forwardProb (L : ℕ) :
    h.seqProb x L = ∑ n, h.forwardProb x L n * h.trans n h.stop := by
  rw [seqProb, sum_snoc_ite]
  simp only [completeProb_snoc, forwardProb]
  rw [sum_last_mul]

/-- **Termination for the transition-count path sum of a sequence.** For a hidden Markov model
with a finite set of states and transition weights $T$ in a commutative semiring, letters
$x_1, x_2, \dots$, $L \in \mathbb{N}$ and states $i, j$,

$$t_{i,j}(X) = \sum_{n} t_{i,j}(X_L, n)\, T_{n,\mathrm{End}} +
  [j = \mathrm{End}]\, f(X_L, i)\, T_{i,\mathrm{End}}.$$

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Theorem 1, Eq. (4). -/
theorem seqTransPathSum_eq (L : ℕ) (i j : S) :
    h.seqTransPathSum x L i j =
      ∑ n, h.transPathSum x i j L n * h.trans n h.stop +
        if j = h.stop then h.forwardProb x L i * h.trans i h.stop else 0 := by
  have e := h.trans_step x i j h.stop L (fun n => h.trans n h.stop)
  rw [seqTransPathSum, sum_snoc_ite]
  simp only [completeProb_snoc, transCount_snoc, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  rw [e]
  by_cases hj : j = h.stop
  · simp [hj]
  · simp [hj, Ne.symm hj]

/-- **Forward-only expected-count recursion for hidden Markov models.** Let $h$ be a hidden
Markov model with a finite set of states, a start state Start, an end state End, transition
weights $T$ and emission weights $E$ in a commutative semiring, let $x_1, x_2, \dots$ be letters
and let $i, j$ be states. Then the forward values $f(X_k, m)$ and the path sums
$t_{i,j}(X_k, m)$ satisfy

$$f(X_0, m) = [m = \mathrm{Start}], \qquad t_{i,j}(X_0, m) = 0,$$

$$f(X_{k+1}, m) = \sum_{n} f(X_k, n)\, T_{n,m}\, E_m(x_{k+1}),$$

$$t_{i,j}(X_{k+1}, m) = \sum_{n} t_{i,j}(X_k, n)\, T_{n,m}\, E_m(x_{k+1}) +
  [m = j]\, f(X_k, i)\, T_{i,j}\, E_j(x_{k+1})$$

for all $k$ and $m$, and for every length $L$ the sequence $X = x_1 \cdots x_L$ has

$$P(X) = \sum_{n} f(X_L, n)\, T_{n,\mathrm{End}}, \qquad
  t_{i,j}(X) = \sum_{n} t_{i,j}(X_L, n)\, T_{n,\mathrm{End}} +
    [j = \mathrm{End}]\, f(X_L, i)\, T_{i,\mathrm{End}}.$$

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Theorem 1, Eqs. (3)–(4). -/
theorem forward_only_transition_count_recursion (i j : S) :
    (∀ m, h.forwardProb x 0 m = if m = h.start then 1 else 0) ∧
    (∀ m, h.transPathSum x i j 0 m = 0) ∧
    (∀ k m, h.forwardProb x (k + 1) m =
      ∑ n, h.forwardProb x k n * h.trans n m * h.emit m (x (k + 1))) ∧
    (∀ k m, h.transPathSum x i j (k + 1) m =
      ∑ n, h.transPathSum x i j k n * h.trans n m * h.emit m (x (k + 1)) +
        if m = j then h.forwardProb x k i * h.trans i j * h.emit j (x (k + 1)) else 0) ∧
    (∀ L, h.seqProb x L = ∑ n, h.forwardProb x L n * h.trans n h.stop) ∧
    (∀ L, h.seqTransPathSum x L i j =
      ∑ n, h.transPathSum x i j L n * h.trans n h.stop +
        if j = h.stop then h.forwardProb x L i * h.trans i h.stop else 0) :=
  ⟨h.forwardProb_zero x, h.transPathSum_zero x i j, h.forwardProb_succ x,
    h.transPathSum_succ x i j, h.seqProb_eq_sum_forwardProb x,
    fun L => h.seqTransPathSum_eq x L i j⟩

section Emission

variable [DecidableEq O]

/-- **Initial emission-count path sums.** For a hidden Markov model with a finite set of states
and weights in a commutative semiring, letters $x_1, x_2, \dots$, states $i, m$ and a letter
$y$, $e_i(y, X_0, m) = 0$.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Theorem 2, the initialisation step. -/
theorem emitPathSum_zero (i : S) (y : O) (m : S) : h.emitPathSum x i y 0 m = 0 := by
  simp [emitPathSum, emitCount]

/-- **Forward recursion for emission-count path sums.** For a hidden Markov model with a finite
set of states, transition weights $T$ and emission weights $E$ in a commutative semiring,
letters $x_1, x_2, \dots$, states $i, m$, a letter $y$ and $k \in \mathbb{N}$,

$$e_i(y, X_{k+1}, m) = \sum_{n} e_i(y, X_k, n)\, T_{n,m}\, E_m(x_{k+1}) +
  [m = i \wedge x_{k+1} = y]\, f(X_{k+1}, i).$$

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Theorem 2, the recursion, here with the added term written as the forward
value $f(X_{k+1}, i)$. -/
theorem emitPathSum_succ (i : S) (y : O) (k : ℕ) (m : S) :
    h.emitPathSum x i y (k + 1) m =
      ∑ n, h.emitPathSum x i y k n * h.trans n m * h.emit m (x (k + 1)) +
        if m = i ∧ x (k + 1) = y then h.forwardProb x (k + 1) i else 0 := by
  have e := h.emit_step x i y k (m = i ∧ x (k + 1) = y)
    (fun n => h.trans n m * h.emit m (x (k + 1)))
  rw [emitPathSum, sum_snoc_ite]
  simp only [pathProb_snoc, emitCount_snoc, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  convert e using 1
  · refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  · by_cases hb : m = i ∧ x (k + 1) = y
    · obtain ⟨rfl, hy⟩ := hb
      simp [hy, forwardProb_succ, mul_assoc]
    · simp [hb, mul_assoc]

/-- **Termination for the emission-count path sum of a sequence.** For a hidden Markov model
with a finite set of states and transition weights $T$ in a commutative semiring, letters
$x_1, x_2, \dots$, $L \in \mathbb{N}$, a state $i$ and a letter $y$,

$$e_i(y, X) = \sum_{n} e_i(y, X_L, n)\, T_{n,\mathrm{End}}.$$

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Theorem 2, the termination step, Eq. (7). -/
theorem seqEmitPathSum_eq (L : ℕ) (i : S) (y : O) :
    h.seqEmitPathSum x L i y = ∑ n, h.emitPathSum x i y L n * h.trans n h.stop := by
  rw [seqEmitPathSum, sum_snoc_ite]
  simp only [completeProb_snoc, Fin.init_snoc, emitPathSum]
  rw [sum_last_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

end Emission

/-! ## The forward sweeps -/

/-- **One step of the transition-count sweep.** For a hidden Markov model with a finite set of
states, transition weights $T$ and emission weights $E$ in a commutative semiring, states $i, j$,
a letter $a$ and a pair $(f, t)$ of functions on the states, the next pair is

$$f'(m) = \sum_{n} f(n)\, T_{n,m}\, E_m(a), \qquad
  t'(m) = \sum_{n} t(n)\, T_{n,m}\, E_m(a) + [m = j]\, f(i)\, T_{i,j}\, E_j(a).$$

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Theorem 1, the recursion Eq. (3). -/
def transStep (i j : S) (a : O) (p : (S → R) × (S → R)) : (S → R) × (S → R) :=
  (fun m => ∑ n, p.1 n * h.trans n m * h.emit m a,
    fun m => ∑ n, p.2 n * h.trans n m * h.emit m a +
      if m = j then p.1 i * h.trans i j * h.emit j a else 0)

/-- **Forward-only transition-count sweep.** For a hidden Markov model with a finite set of
states and weights in a commutative semiring, letters $x_1, x_2, \dots$ (the value `x 0` is not
used) and states $i, j$, the sweep starts from the pair $(f_0, t_0)$ with
$f_0(m) = [m = \mathrm{Start}]$ and $t_0 = 0$, and its value at $k + 1$ is `transStep` with the
letter $x_{k+1}$ applied to its value at $k$.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", the algorithm of Theorem 1 (initialisation and recursion Eq. (3)). -/
def transSweep (i j : S) : ℕ → (S → R) × (S → R)
  | 0 => (fun m => if m = h.start then 1 else 0, fun _ => 0)
  | k + 1 => h.transStep i j (x (k + 1)) (transSweep i j k)

/-- **Termination of the transition-count sweep.** For a hidden Markov model with a finite set of
states and transition weights $T$ in a commutative semiring, states $i, j$ and a pair $(f, t)$
of functions on the states, the result is the pair

$$\Bigl(\sum_{n} f(n)\, T_{n,\mathrm{End}},\ \sum_{n} t(n)\, T_{n,\mathrm{End}} +
  [j = \mathrm{End}]\, f(i)\, T_{i,\mathrm{End}}\Bigr).$$

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Theorem 1, Eq. (4). -/
def transFinish (i j : S) (p : (S → R) × (S → R)) : R × R :=
  (∑ n, p.1 n * h.trans n h.stop,
    ∑ n, p.2 n * h.trans n h.stop + if j = h.stop then p.1 i * h.trans i h.stop else 0)

/-- **The transition-count sweep keeps the forward values and path sums.** For a hidden
Markov model with a finite set of states and weights in a commutative semiring, letters
$x_1, x_2, \dots$, states $i, j$ and $k \in \mathbb{N}$, the value of the transition-count sweep
at $k$ is the pair of functions $m \mapsto f(X_k, m)$ and $m \mapsto t_{i,j}(X_k, m)$.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Theorem 1 and its proof, parts (2) and (3). -/
theorem transSweep_eq (i j : S) :
    ∀ k, h.transSweep x i j k = (h.forwardProb x k, h.transPathSum x i j k)
  | 0 => Prod.ext (funext fun m => (h.forwardProb_zero x m).symm)
      (funext fun m => (h.transPathSum_zero x i j m).symm)
  | k + 1 => by
      rw [transSweep, transSweep_eq i j k]
      exact Prod.ext (funext fun m => (h.forwardProb_succ x k m).symm)
        (funext fun m => (h.transPathSum_succ x i j k m).symm)

/-- **The forward sweep computes the transition-count path sum of a sequence.** For a hidden
Markov model with a finite set of states and weights in a commutative semiring, letters
$x_1, x_2, \dots$, states $i, j$ and $L \in \mathbb{N}$, the termination of the
transition-count sweep at $L$ is the pair $(P(X), t_{i,j}(X))$ for $X = x_1 \cdots x_L$.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Theorem 1, Eqs. (3)–(4). -/
theorem transFinish_transSweep (i j : S) (L : ℕ) :
    h.transFinish i j (h.transSweep x i j L) = (h.seqProb x L, h.seqTransPathSum x L i j) := by
  rw [transSweep_eq, transFinish, seqProb_eq_sum_forwardProb, seqTransPathSum_eq]

section Emission

variable [DecidableEq O]

/-- **One step of the emission-count sweep.** For a hidden Markov model with a finite set of
states, transition weights $T$ and emission weights $E$ in a commutative semiring, a state $i$,
letters $y, a$ and a pair $(f, e)$ of functions on the states, the next pair is

$$f'(m) = \sum_{n} f(n)\, T_{n,m}\, E_m(a), \qquad
  e'(m) = \sum_{n} e(n)\, T_{n,m}\, E_m(a) + [m = i \wedge a = y]\, f'(i).$$

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Theorem 2, the recursion, with the added term written as $f'(i)$. -/
def emitStep (i : S) (y a : O) (p : (S → R) × (S → R)) : (S → R) × (S → R) :=
  (fun m => ∑ n, p.1 n * h.trans n m * h.emit m a,
    fun m => ∑ n, p.2 n * h.trans n m * h.emit m a +
      if m = i ∧ a = y then ∑ n, p.1 n * h.trans n i * h.emit i a else 0)

/-- **Forward-only emission-count sweep.** For a hidden Markov model with a finite set of
states and weights in a commutative semiring, letters $x_1, x_2, \dots$ (the value `x 0` is not
used), a state $i$ and a letter $y$, the sweep starts from the pair $(f_0, e_0)$ with
$f_0(m) = [m = \mathrm{Start}]$ and $e_0 = 0$, and its value at $k + 1$ is `emitStep` with the
letter $x_{k+1}$ applied to its value at $k$.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", the algorithm of Theorem 2 (initialisation and recursion). -/
def emitSweep (i : S) (y : O) : ℕ → (S → R) × (S → R)
  | 0 => (fun m => if m = h.start then 1 else 0, fun _ => 0)
  | k + 1 => h.emitStep i y (x (k + 1)) (emitSweep i y k)

/-- **Termination of the emission-count sweep.** For a hidden Markov model with a finite set of
states and transition weights $T$ in a commutative semiring and a pair $(f, e)$ of functions on
the states, the result is the pair
$\bigl(\sum_{n} f(n)\, T_{n,\mathrm{End}},\ \sum_{n} e(n)\, T_{n,\mathrm{End}}\bigr)$.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Theorem 2, the termination step, Eq. (7). -/
def emitFinish (p : (S → R) × (S → R)) : R × R :=
  (∑ n, p.1 n * h.trans n h.stop, ∑ n, p.2 n * h.trans n h.stop)

/-- **The emission-count sweep keeps the forward values and path sums.** For a hidden
Markov model with a finite set of states and weights in a commutative semiring, letters
$x_1, x_2, \dots$, a state $i$, a letter $y$ and $k \in \mathbb{N}$, the value of the
emission-count sweep at $k$ is the pair of functions $m \mapsto f(X_k, m)$ and
$m \mapsto e_i(y, X_k, m)$.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Theorem 2. -/
theorem emitSweep_eq (i : S) (y : O) :
    ∀ k, h.emitSweep x i y k = (h.forwardProb x k, h.emitPathSum x i y k)
  | 0 => Prod.ext (funext fun m => (h.forwardProb_zero x m).symm)
      (funext fun m => (h.emitPathSum_zero x i y m).symm)
  | k + 1 => by
      rw [emitSweep, emitSweep_eq i y k]
      refine Prod.ext (funext fun m => (h.forwardProb_succ x k m).symm) (funext fun m => ?_)
      change _ = h.emitPathSum x i y (k + 1) m
      rw [h.emitPathSum_succ x i y k m, h.forwardProb_succ x k i]
      rfl

/-- **The forward sweep computes the emission-count path sum of a sequence.** For a hidden
Markov model with a finite set of states and weights in a commutative semiring, letters
$x_1, x_2, \dots$, a state $i$, a letter $y$ and $L \in \mathbb{N}$, the termination of the
emission-count sweep at $L$ is the pair $(P(X), e_i(y, X))$ for $X = x_1 \cdots x_L$.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Theorem 2, Eq. (7). -/
theorem emitFinish_emitSweep (i : S) (y : O) (L : ℕ) :
    h.emitFinish (h.emitSweep x i y L) = (h.seqProb x L, h.seqEmitPathSum x L i y) := by
  rw [emitSweep_eq, emitFinish, seqProb_eq_sum_forwardProb, seqEmitPathSum_eq]

end Emission

end Paths

/-! ## One Baum-Welch iteration -/

section BaumWelch

variable [Semifield R] [Fintype S] [DecidableEq S] (h : StartEndHMM S O R) {ι : Type*}
  [Fintype ι] (len : ι → ℕ) (seq : ι → ℕ → O)

/-- **Baum-Welch update of a transition weight.** For a hidden Markov model with a finite set of
states and weights in a semifield, a finite family of training sequences, the sequence $X$ having
length `len X` and letters `seq X 1, …, seq X (len X)`, and states $i, j$, the updated transition
weight is

$$T^{\mathrm{new}}_{i,j} = \frac{\sum_{X} t_{i,j}(X)/P(X)}
  {\sum_{j'} \sum_{X} t_{i,j'}(X)/P(X)},$$

with Lean's convention $a / 0 = 0$ for a vanishing $P(X)$ or denominator.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training", Eq. (1). -/
def baumWelchTrans (i j : S) : R :=
  (∑ X, h.seqTransPathSum (seq X) (len X) i j / h.seqProb (seq X) (len X)) /
    ∑ j', ∑ X, h.seqTransPathSum (seq X) (len X) i j' / h.seqProb (seq X) (len X)

/-- **Baum-Welch update of an emission weight.** For a hidden Markov model with a finite set of
states, a finite alphabet and weights in a semifield, a finite family of training sequences, the
sequence $X$ having length `len X` and letters `seq X 1, …, seq X (len X)`, a state $i$ and a letter
$y$, the updated emission weight is

$$E^{\mathrm{new}}_{i}(y) = \frac{\sum_{X} e_{i}(y, X)/P(X)}
  {\sum_{y'} \sum_{X} e_{i}(y', X)/P(X)},$$

with Lean's convention $a / 0 = 0$ for a vanishing $P(X)$ or denominator.

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training", Eq. (2). -/
def baumWelchEmit [Fintype O] [DecidableEq O] (i : S) (y : O) : R :=
  (∑ X, h.seqEmitPathSum (seq X) (len X) i y / h.seqProb (seq X) (len X)) /
    ∑ y', ∑ X, h.seqEmitPathSum (seq X) (len X) i y' / h.seqProb (seq X) (len X)

/-- **Baum-Welch transition updates from forward sweeps alone.** For a hidden Markov model with
a finite set of states and weights in a semifield, a finite family of training sequences (the
sequence $X$ having length `len X` and letters `seq X`) and states $i, j$, the updated
transition weight $T^{\mathrm{new}}_{i,j}$ is computed from the terminations of the
transition-count sweeps: with $(P_{X}, t_{X}(j'))$ the termination of the sweep for $i, j'$
over $X$, it equals

$$\Bigl(\sum_X t_X(j)/P_X\Bigr) \Big/ \sum_{j'} \sum_X t_X(j')/P_X.$$

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Eq. (1) with Theorem 1 and the remark after Theorem 2 that the $T$ transition
parameters can be calculated independently. -/
theorem baumWelchTrans_eq_sweep (i j : S) :
    h.baumWelchTrans len seq i j =
      (∑ X, (h.transFinish i j (h.transSweep (seq X) i j (len X))).2 /
          (h.transFinish i j (h.transSweep (seq X) i j (len X))).1) /
        ∑ j', ∑ X, (h.transFinish i j' (h.transSweep (seq X) i j' (len X))).2 /
          (h.transFinish i j' (h.transSweep (seq X) i j' (len X))).1 := by
  simp only [transFinish_transSweep, baumWelchTrans]

/-- **Baum-Welch emission updates from forward sweeps alone.** For a hidden Markov model with a
finite set of states, a finite alphabet and weights in a semifield, a finite family of training
sequences (the sequence $X$ having length `len X` and letters `seq X`), a state $i$ and a
letter $y$, the updated emission weight $E^{\mathrm{new}}_{i}(y)$ is computed from the
terminations of the emission-count sweeps: with $(P_{X}, e_{X}(y'))$ the termination of the
sweep for $i, y'$ over $X$, it equals

$$\Bigl(\sum_X e_X(y)/P_X\Bigr) \Big/ \sum_{y'} \sum_X e_X(y')/P_X.$$

Source: I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC
Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new
algorithm", Eq. (2) with Theorem 2 and the remark after it that the $E$ emission parameters can
be calculated independently. -/
theorem baumWelchEmit_eq_sweep [Fintype O] [DecidableEq O] (i : S) (y : O) :
    h.baumWelchEmit len seq i y =
      (∑ X, (h.emitFinish (h.emitSweep (seq X) i y (len X))).2 /
          (h.emitFinish (h.emitSweep (seq X) i y (len X))).1) /
        ∑ y', ∑ X, (h.emitFinish (h.emitSweep (seq X) i y' (len X))).2 /
          (h.emitFinish (h.emitSweep (seq X) i y' (len X))).1 := by
  simp only [emitFinish_emitSweep, baumWelchEmit]

end BaumWelch

end StartEndHMM

end MathlibExt.Probability.HiddenMarkovForwardCounts
