/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.BdDbMoran
public import Domains.Biology.Ecology.BirthDeathMoran
import MathlibExt.Probability.MarkovChain.AbsorptionComparison
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import MathlibExt.Probability.MarkovChain.AbsorptionTimes
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proliferation processes on graphs

Bernoulli and binomial proliferation on a finite simple graph, after Alcalde Cuesta, Guerberoff and
Lozano Rojo. A vertex is chosen with probability proportional to its fitness, `r` for a mutant and
`1` for a resident. A chosen resident replaces a uniformly random neighbour by a resident, as in the
birth-death Moran process. A chosen mutant turns all its neighbours into mutants with probability
`p` (Bernoulli proliferation), or each neighbour independently with probability `p` (binomial
proliferation).

## Main definitions

* `bernoulliMatrix`, `binomialMatrix`: the transition matrices on the sets of mutants.
* `meanFixationProb`: the fixation probability of a single mutant placed at a uniformly random
  vertex.
* `absorptionTime`, `fixationTime`: the expected absorption time, and the expected absorption time
  given fixation, as series of tail probabilities.
* `meanAbsorptionTime`, `meanFixationTime`: their plain averages over the states with one mutant.

## Main results

* `existsUnique_criticalProliferation`: on a connected graph with at least two vertices and for
  `r > 0`, each of the two processes has a unique parameter `p_c ∈ (0, 1]` at which its mean
  fixation probability equals that of the Moran process; proliferation fixes more often above
  `p_c` and less often below.
* `tendsto_atTop_fixation_absorption`: on a connected graph and for `0 < p ≤ 1`, as `r → ∞`,
  fixation from any set other than `∅` and `V` becomes certain, and the absorption and fixation
  times converge to the same limit, for the Moran process and for both proliferation processes.

## Implementation notes

Both processes are instances of `transitionMatrix G q r` for a kernel `q v A` on the sets `A` of
neighbours of `v`. The Moran process is the kernel `moranKernel`, and `transitionMatrix_moranKernel`
identifies it with `BirthDeathMoran.transitionMatrix` on graphs without isolated vertices. The
first-step systems are solved through the nonsingular matrix `fsMatrix`, whose solutions depend
continuously on the entries (`tendsto_of_fsMatrix`); the limits as `r → ∞` pass to the chain
`redMatrix` in which only mutants reproduce. The fixation probability is monotone in the set of
mutants through the lazy chain `lazyMatrix`, and kernels are compared with superharmonic functions
(`fixationProbFrom_le_add`). `absorptionTime` and `fixationTime` are the series of
`StochasticMatrix.meanAbsorptionTime` and `StochasticMatrix.meanConditionalAbsorptionTime` for a
matrix indexed by the sets of vertices rather than by `Fin (M + 1)`; `hasSum_absorptionTime` and
`hasSum_fixationTime` transport to `StochasticMatrix` through an enumeration of the sets with `∅`
first and `V` last.

## References

* F. Alcalde Cuesta, G. Guerberoff and Á. Lozano Rojo, "Absorption and fixation times for
  evolutionary processes on graphs", R. Soc. Open Sci. 13 (2026) 260131, arXiv:2601.09737v1.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix

namespace Domains.Biology.Ecology.ProliferationProcess

open Domains.Biology.Ecology.DeathBirthMoran (fitness fitness_pos)
open Domains.Biology.Ecology.BirthDeathMoran (dispersal dispersal_nonneg sum_dispersal
  dispersal_pos_of_adj)
open Domains.Biology.Ecology.BdDbMoran (fixationProbFrom)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The model -/

-- The weight with which a reproducing mutant at `v` turns the vertices of `A` into mutants under
-- Bernoulli proliferation: `p` for the whole neighbourhood and `1 - p` for no vertex.
noncomputable def bernoulliKernel (p : ℝ) (v : V) (A : Finset V) : ℝ :=
  (if A = G.neighborFinset v then p else 0) + (if A = ∅ then 1 - p else 0)

-- The weight with which a reproducing mutant at `v` turns the vertices of `A ⊆ N(v)` into mutants
-- under binomial proliferation: `p ^ |A| * (1 - p) ^ (deg v - |A|)`.
noncomputable def binomialKernel (p : ℝ) (v : V) (A : Finset V) : ℝ :=
  p ^ #A * (1 - p) ^ (#(G.neighborFinset v) - #A)

-- The transition matrix of the process in which a reproducing resident at `v` replaces the
-- individual at `u` with weight `dispersal G v u`, and a reproducing mutant at `v` turns the
-- vertices of `A ⊆ N(v)` into mutants with weight `q v A`.
noncomputable def transitionMatrix (q : V → Finset V → ℝ) (r : ℝ) :
    Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun S T => ∑ v, fitness r S v / (∑ w, fitness r S w) *
    if v ∈ S then ∑ A ∈ (G.neighborFinset v).powerset, q v A * (if S ∪ A = T then 1 else 0)
    else ∑ u, dispersal G v u * (if S.erase u = T then 1 else 0)

/-- **Transition matrix of Bernoulli proliferation on a graph.** A state is the set $S$ of the
vertices of the finite simple graph $G$ that hold mutants; the other vertices hold residents. The
individual at $v$ has fitness $f_S(v) = r$ if $v \in S$ and $f_S(v) = 1$ otherwise, and
$F_S = \sum_w f_S(w)$. The entry at $(S, T)$ is the sum over the vertices $v$ of $f_S(v) / F_S$
times
- for a resident $v \notin S$, the sum of $q(v, u)$ over the vertices $u$ with
  $S \setminus \{u\} = T$, where $q(v, u) = 1 / \deg v$ for each neighbour $u$ of $v$ and $0$ for
  the other vertices, except that a vertex $v$ with no neighbour has $q(v, v) = 1$
  (`BirthDeathMoran.dispersal`);
- for a mutant $v \in S$, $p$ if $S \cup N(v) = T$, plus $1 - p$ if $S = T$, where $N(v)$ is the
  set of neighbours of $v$,

with $x / 0$ read as $0$. When $r > 0$, $0 \le p \le 1$, $G$ has a vertex and no vertex of $G$ is
isolated, these are the probabilities of one step of the source's process: a vertex is chosen with
probability proportional to its fitness; a chosen resident replaces a uniformly random neighbour by
a resident; a chosen mutant turns all its neighbours into mutants with probability $p$, and
nothing happens otherwise.

Source: introduced here, for Bernoulli proliferation of F. Alcalde Cuesta, G. Guerberoff and Á.
Lozano Rojo, "Absorption and fixation times for evolutionary processes on graphs", R. Soc. Open Sci.
13 (2026) 260131, numbering of arXiv:2601.09737v1 (the version read), Section 2, which is stated
there for a connected undirected graph, $r > 0$ and $p \in [0, 1]$. -/
noncomputable def bernoulliMatrix (r p : ℝ) : Matrix (Finset V) (Finset V) ℝ :=
  transitionMatrix G (bernoulliKernel G p) r

/-- **Transition matrix of binomial proliferation on a graph.** A state is the set $S$ of the
vertices of the finite simple graph $G$ that hold mutants; the other vertices hold residents. The
individual at $v$ has fitness $f_S(v) = r$ if $v \in S$ and $f_S(v) = 1$ otherwise, and
$F_S = \sum_w f_S(w)$. The entry at $(S, T)$ is the sum over the vertices $v$ of $f_S(v) / F_S$
times
- for a resident $v \notin S$, the sum of $q(v, u)$ over the vertices $u$ with
  $S \setminus \{u\} = T$, where $q(v, u) = 1 / \deg v$ for each neighbour $u$ of $v$ and $0$ for
  the other vertices, except that a vertex $v$ with no neighbour has $q(v, v) = 1$
  (`BirthDeathMoran.dispersal`);
- for a mutant $v \in S$, the sum of $p^{|A|} (1 - p)^{\deg v - |A|}$ over the sets $A$ of
  neighbours of $v$ with $S \cup A = T$,

with $x / 0$ read as $0$ and, in the weights at $p = 0$ and $p = 1$, $0^0$ read as $1$. When
$r > 0$, $0 \le p \le 1$, $G$ has a vertex and no vertex of $G$ is isolated, these are the
probabilities of one step of the source's process: a vertex is chosen with probability proportional
to its fitness; a chosen resident replaces a uniformly random neighbour by a resident; a chosen
mutant turns each of its neighbours into a mutant with probability $p$, independently.

Source: introduced here, for binomial proliferation of F. Alcalde Cuesta, G. Guerberoff and Á.
Lozano Rojo, "Absorption and fixation times for evolutionary processes on graphs", R. Soc. Open Sci.
13 (2026) 260131, numbering of arXiv:2601.09737v1 (the version read), Section 2, which is stated
there for a connected undirected graph, $r > 0$ and $p \in [0, 1]$. -/
noncomputable def binomialMatrix (r p : ℝ) : Matrix (Finset V) (Finset V) ℝ :=
  transitionMatrix G (binomialKernel G p) r

/-- **Mean fixation probability of a process on mutant sets.** For a real matrix $P$ indexed by
the sets of vertices of a finite vertex set $V$, the average $\frac{1}{N} \sum_v \Phi_{\{v\}}$ over
the $N$ vertices of $\Phi_{\{v\}}$ (`BdDbMoran.fixationProbFrom P {v}`), the limit as
$n \to \infty$ of $P^n(\{v\}, V)$. Where the limit does not exist, $\Phi_{\{v\}}$ is an
unspecified value, and $x / 0$ is read as $0$, so an empty vertex set gives $0$. When $P$ is a
stochastic matrix under which $V$ is absorbing, $\Phi_{\{v\}}$ is the probability that a single
mutant at $v$ takes over, and the average is the fixation probability of a single mutant placed
at a uniformly random vertex; with one vertex $v$, $\{v\} = V$ and the average is $1$.

Source: introduced here, for the mean fixation probability $\Phi_1$ of F. Alcalde Cuesta, G.
Guerberoff and Á. Lozano Rojo, "Absorption and fixation times for evolutionary processes on
graphs", R. Soc. Open Sci. 13 (2026) 260131, numbering of arXiv:2601.09737v1 (the version read),
Section 2, which is stated there for the Moran process and the two proliferation processes. -/
noncomputable def meanFixationProb (P : Matrix (Finset V) (Finset V) ℝ) : ℝ :=
  (∑ v, fixationProbFrom P {v}) / Fintype.card V

/-- **Absorption time of a process on mutant sets.** For a real matrix $P$ indexed by the sets of
vertices of a finite vertex set $V$ and a set $S$, the sum
$\sum_{t \ge 0} (1 - P^t(S, \emptyset) - P^t(S, V))$, read as $0$ unless the series converges
absolutely. When $P$ is a stochastic matrix under which $\emptyset$ and $V$ are absorbing and the
process started at $S$ is absorbed with probability $1$, the term of index $t$ is the probability
$P(\tau > t)$ that the process started at $S$ has not reached $\emptyset$ or $V$ by step $t$, and
the sum is the mean $E[\tau]$ of the absorption time $\tau$.

Source: introduced here, for the absorption time $\tau_S$ of F. Alcalde Cuesta, G. Guerberoff and
Á. Lozano Rojo, "Absorption and fixation times for evolutionary processes on graphs", R. Soc. Open
Sci. 13 (2026) 260131, numbering of arXiv:2601.09737v1 (the version read), Section 2, which is
stated there for the Moran process and the two proliferation processes. -/
noncomputable def absorptionTime (P : Matrix (Finset V) (Finset V) ℝ) (S : Finset V) : ℝ :=
  ∑' t : ℕ, (1 - (P ^ t) S ∅ - (P ^ t) S univ)

/-- **Fixation time of a process on mutant sets.** For a real matrix $P$ indexed by the sets of
vertices of a finite vertex set $V$ and a set $S$, the sum
$\sum_{t \ge 0} (1 - P^t(S, V) / \Phi_S)$, where $\Phi_S$ (`BdDbMoran.fixationProbFrom P S`) is
the limit as $n \to \infty$ of $P^n(S, V)$, with an unspecified value where the limit does not
exist. The sum is read as $0$ unless the series converges absolutely, and $x / 0$ is read as $0$;
when $\Phi_S = 0$ the terms are $1$ and the value is $0$. When $P$ is a stochastic matrix under
which $\emptyset$ and $V$ are absorbing, the process started at $S$ is absorbed with probability
$1$ and $\Phi_S > 0$, the term of index $t$ is the probability $P(\tau > t \mid \text{fixation})$
that the process started at $S$ has not reached $V$ by step $t$, given that it reaches $V$, and
the sum is the mean $E[\tau \mid \text{fixation}]$ of the absorption time given fixation.

Source: introduced here, for the fixation time $T_S$ of F. Alcalde Cuesta, G. Guerberoff and Á.
Lozano Rojo, "Absorption and fixation times for evolutionary processes on graphs", R. Soc. Open Sci.
13 (2026) 260131, numbering of arXiv:2601.09737v1 (the version read), Section 2, which is stated
there for the Moran process and the two proliferation processes. -/
noncomputable def fixationTime (P : Matrix (Finset V) (Finset V) ℝ) (S : Finset V) : ℝ :=
  ∑' t : ℕ, (1 - (P ^ t) S univ / fixationProbFrom P S)

/-- **Mean absorption time of a single mutant.** For a real matrix $P$ indexed by the sets of
vertices of a finite vertex set $V$, the average $\frac{1}{N} \sum_v \tau_{\{v\}}$ over the $N$
vertices of the absorption times $\tau_{\{v\}}$ (`absorptionTime P {v}`) from a single mutant, with
$x / 0$ read as $0$. With one vertex $v$, $\{v\} = V$, and the average is $0$ when $P(V, V) = 1$
and $P(V, \emptyset) = 0$.

Source: introduced here, for the mean absorption time $\tau_1$ of F. Alcalde Cuesta, G. Guerberoff
and Á. Lozano Rojo, "Absorption and fixation times for evolutionary processes on graphs", R. Soc.
Open Sci. 13 (2026) 260131, numbering of arXiv:2601.09737v1 (the version read), Section 2, which
is stated there for the Moran process and the two proliferation processes. -/
noncomputable def meanAbsorptionTime (P : Matrix (Finset V) (Finset V) ℝ) : ℝ :=
  (∑ v, absorptionTime P {v}) / Fintype.card V

/-- **Mean fixation time of a single mutant.** For a real matrix $P$ indexed by the sets of
vertices of a finite vertex set $V$, the plain average $\frac{1}{N} \sum_v T_{\{v\}}$ over the $N$
vertices of the fixation times $T_{\{v\}}$ (`fixationTime P {v}`) from a single mutant, with
$x / 0$ read as $0$. It is the plain average, not the average weighted by the fixation
probabilities $\Phi_{\{v\}}$. With one vertex $v$, $\{v\} = V$, and the average is $0$ when
$P(V, V) = 1$ and $P(V, \emptyset) = 0$.

Source: introduced here, for the mean fixation time $T_1$ of F. Alcalde Cuesta, G. Guerberoff and
Á. Lozano Rojo, "Absorption and fixation times for evolutionary processes on graphs", R. Soc. Open
Sci. 13 (2026) 260131, numbering of arXiv:2601.09737v1 (the version read), Section 2 (the average
of $T_S$ over the sets $S$ with one element), which is stated there for the Moran process and the
two proliferation processes. -/
noncomputable def meanFixationTime (P : Matrix (Finset V) (Finset V) ℝ) : ℝ :=
  (∑ v, fixationTime P {v}) / Fintype.card V

/-! ### Kernels -/

-- A kernel is a probability distribution on the sets of neighbours of each vertex.
def IsKernel (q : V → Finset V → ℝ) : Prop :=
  (∀ v A, 0 ≤ q v A) ∧ ∀ v, ∑ A ∈ (G.neighborFinset v).powerset, q v A = 1

section Kernels

variable {G}

-- For `0 ≤ p ≤ 1`, the Bernoulli weights form a kernel.
theorem bernoulliKernel_isKernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsKernel G (bernoulliKernel G p) := by
  refine ⟨fun v A => ?_, fun v => ?_⟩
  · unfold bernoulliKernel
    split_ifs <;> linarith
  · unfold bernoulliKernel
    rw [sum_add_distrib, sum_ite_eq' _ _ (fun _ => p), sum_ite_eq' _ _ (fun _ => 1 - p)]
    simp only [mem_powerset, subset_refl, ↓reduceIte, empty_subset]
    ring

omit [DecidableEq V] in
-- For `0 ≤ p ≤ 1`, the binomial weights form a kernel.
theorem binomialKernel_isKernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsKernel G (binomialKernel G p) := by
  refine ⟨fun v A => ?_, fun v => ?_⟩
  · unfold binomialKernel
    have : 0 ≤ 1 - p := by linarith
    positivity
  · unfold binomialKernel
    rw [sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]

end Kernels

/-! ### The transition matrix -/

section Transition

variable {G} {q : V → Finset V → ℝ} {r : ℝ}

-- The one-step expectation of a function `g` of the mutant set.
private theorem sum_transitionMatrix_mul (q : V → Finset V → ℝ) (r : ℝ) (S : Finset V)
    (g : Finset V → ℝ) :
    ∑ T, transitionMatrix G q r S T * g T =
      ∑ v, fitness r S v / (∑ w, fitness r S w) *
        if v ∈ S then ∑ A ∈ (G.neighborFinset v).powerset, q v A * g (S ∪ A)
        else ∑ u, dispersal G v u * g (S.erase u) := by
  simp only [transitionMatrix, Matrix.of_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    ring
  · simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    ring

private theorem transitionMatrix_nonneg (hq : IsKernel G q) (hr : 0 < r) (S T : Finset V) :
    0 ≤ transitionMatrix G q r S T := by
  simp only [transitionMatrix, Matrix.of_apply]
  refine sum_nonneg fun v _ => mul_nonneg (div_nonneg (fitness_pos hr S v).le
    (sum_nonneg fun w _ => (fitness_pos hr S w).le)) ?_
  split_ifs
  · exact sum_nonneg fun A _ => mul_nonneg (hq.1 v A) (by split_ifs <;> norm_num)
  · exact sum_nonneg fun u _ =>
      mul_nonneg (dispersal_nonneg (G := G) v u) (by split_ifs <;> norm_num)

-- The one-step expectation of a function that takes the value `c` at every set reachable in one
-- step is `c`.
private theorem sum_transitionMatrix_mul_of_forall [Nonempty V] (hq : IsKernel G q) (hr : 0 < r)
    (S : Finset V) {g : Finset V → ℝ} {c : ℝ}
    (hg : ∀ v ∈ S, ∀ A ⊆ G.neighborFinset v, g (S ∪ A) = c)
    (hg' : ∀ v ∉ S, ∀ u, g (S.erase u) = c) :
    ∑ T, transitionMatrix G q r S T * g T = c := by
  rw [sum_transitionMatrix_mul]
  have hF : 0 < ∑ w, fitness r S w := sum_pos (fun w _ => fitness_pos hr S w) univ_nonempty
  have hinner : ∀ v, (if v ∈ S then ∑ A ∈ (G.neighborFinset v).powerset, q v A * g (S ∪ A)
      else ∑ u, dispersal G v u * g (S.erase u)) = c := by
    intro v
    split_ifs with hv
    · rw [sum_congr rfl fun A hA => by rw [hg v hv A (mem_powerset.mp hA)], ← sum_mul, hq.2 v,
        one_mul]
    · rw [sum_congr rfl fun u _ => by rw [hg' v hv u], ← sum_mul, sum_dispersal (G := G), one_mul]
  simp only [hinner, ← sum_mul, ← sum_div]
  rw [div_self hF.ne', one_mul]

private theorem transitionMatrix_mem_rowStochastic [Nonempty V] (hq : IsKernel G q) (hr : 0 < r) :
    transitionMatrix G q r ∈ Matrix.rowStochastic ℝ (Finset V) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨transitionMatrix_nonneg hq hr, fun S => ?_⟩
  simpa using sum_transitionMatrix_mul_of_forall (g := fun _ => 1) (c := 1) hq hr S
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

private theorem transitionMatrix_empty [Nonempty V] (hq : IsKernel G q) (hr : 0 < r) :
    transitionMatrix G q r ∅ ∅ = 1 := by
  have h := sum_transitionMatrix_mul_of_forall (g := fun T => if T = ∅ then 1 else 0) (c := 1)
    hq hr ∅ (fun v hv => absurd hv (notMem_empty v)) (fun _ _ _ => by simp)
  simpa using h

private theorem transitionMatrix_univ [Nonempty V] (hq : IsKernel G q) (hr : 0 < r) :
    transitionMatrix G q r univ univ = 1 := by
  have h := sum_transitionMatrix_mul_of_forall (g := fun T => if T = univ then 1 else 0) (c := 1)
    hq hr univ (fun _ _ _ _ => by simp) (fun v hv => absurd (mem_univ v) hv)
  simpa using h

end Transition

/-! ### Reaching the absorbing states -/

-- A good chain on mutant sets: stochastic, with `∅` and `V` absorbing, and every other set reaching
-- one of them.
def IsGood (P : Matrix (Finset V) (Finset V) ℝ) : Prop :=
  P ∈ Matrix.rowStochastic ℝ (Finset V) ∧ P ∅ ∅ = 1 ∧ P univ univ = 1 ∧
    ∀ S, S ≠ ∅ → S ≠ univ → ∃ n, ∃ b ∈ ({∅, univ} : Finset (Finset V)), 0 < (P ^ n) S b

-- For every edge `v w`, the kernel gives positive weight to some set of neighbours of `v` that
-- contains `w`.
def Spreads (q : V → Finset V → ℝ) : Prop :=
  ∀ v w, G.Adj v w → ∃ A ⊆ G.neighborFinset v, w ∈ A ∧ 0 < q v A

section Reach

variable {G} {q : V → Finset V → ℝ} {r : ℝ}

-- One step of a chain with nonnegative entries: `Pⁿ⁺¹(S, U) ≥ P(S, T) Pⁿ(T, U)`.
private theorem pow_succ_apply_pos {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ∀ x y, 0 ≤ P x y) {x y z : X} {n : ℕ} (h1 : 0 < P x y) (h2 : 0 < (P ^ n) y z) :
    0 < (P ^ (n + 1)) x z := by
  rw [pow_succ', Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos h1 h2) (single_le_sum (f := fun c => P x c * (P ^ n) c z)
    (fun c _ => mul_nonneg (hP x c) (Matrix.pow_apply_nonneg hP n c z)) (mem_univ y))

-- A resident at `u` adjacent to a mutant at `w` replaces it with positive probability.
private theorem transitionMatrix_erase_pos (hq : IsKernel G q) (hr : 0 < r) {S : Finset V} {u w : V}
    (hu : u ∉ S) (hadj : G.Adj u w) : 0 < transitionMatrix G q r S (S.erase w) := by
  have hF : 0 < ∑ x, fitness r S x := sum_pos (fun x _ => fitness_pos hr S x) ⟨u, mem_univ u⟩
  simp only [transitionMatrix, Matrix.of_apply]
  have hterm : ∀ v ∈ univ, 0 ≤ fitness r S v / (∑ x, fitness r S x) *
      (if v ∈ S then ∑ A ∈ (G.neighborFinset v).powerset,
          q v A * (if S ∪ A = S.erase w then 1 else 0)
        else ∑ x, dispersal G v x * (if S.erase x = S.erase w then 1 else 0)) := by
    intro v _
    refine mul_nonneg (div_nonneg (fitness_pos hr S v).le hF.le) ?_
    split_ifs
    · exact sum_nonneg fun A _ => mul_nonneg (hq.1 v A) (by split_ifs <;> norm_num)
    · exact sum_nonneg fun x _ => mul_nonneg (dispersal_nonneg (G := G) v x)
        (by split_ifs <;> norm_num)
  refine lt_of_lt_of_le ?_ (single_le_sum hterm (mem_univ u))
  simp only [hu, ↓reduceIte]
  refine mul_pos (div_pos (fitness_pos hr S u) hF) ?_
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun x => dispersal G u x *
    (if S.erase x = S.erase w then (1 : ℝ) else 0)) (fun x _ => mul_nonneg
      (dispersal_nonneg (G := G) u x) (by split_ifs <;> norm_num)) (mem_univ w))
  simp only [↓reduceIte, mul_one]
  exact dispersal_pos_of_adj (G := G) hadj

-- A mutant at `w` turns a set `A` of its neighbours into mutants with positive probability, when
-- the kernel gives `A` a positive weight.
private theorem transitionMatrix_union_pos (hq : IsKernel G q) (hr : 0 < r) {S : Finset V} {w : V}
    (hw : w ∈ S) {B : Finset V} (hB : B ⊆ G.neighborFinset w) (hfull : 0 < q w B) :
    0 < transitionMatrix G q r S (S ∪ B) := by
  have hF : 0 < ∑ x, fitness r S x := sum_pos (fun x _ => fitness_pos hr S x) ⟨w, mem_univ w⟩
  simp only [transitionMatrix, Matrix.of_apply]
  have hterm : ∀ v ∈ univ, 0 ≤ fitness r S v / (∑ x, fitness r S x) *
      (if v ∈ S then ∑ A ∈ (G.neighborFinset v).powerset,
          q v A * (if S ∪ A = S ∪ B then 1 else 0)
        else ∑ x, dispersal G v x * (if S.erase x = S ∪ B then 1 else 0)) := by
    intro v _
    refine mul_nonneg (div_nonneg (fitness_pos hr S v).le hF.le) ?_
    split_ifs
    · exact sum_nonneg fun A _ => mul_nonneg (hq.1 v A) (by split_ifs <;> norm_num)
    · exact sum_nonneg fun x _ => mul_nonneg (dispersal_nonneg (G := G) v x)
        (by split_ifs <;> norm_num)
  refine lt_of_lt_of_le ?_ (single_le_sum hterm (mem_univ w))
  simp only [hw, ↓reduceIte]
  refine mul_pos (div_pos (fitness_pos hr S w) hF) ?_
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun A => q w A *
    (if S ∪ A = S ∪ B then (1 : ℝ) else 0)) (fun A _ => mul_nonneg
      (hq.1 w A) (by split_ifs <;> norm_num)) (mem_powerset.mpr hB))
  simp only [↓reduceIte, mul_one]
  exact hfull

-- On a connected graph, every set other than `V` reaches `∅`.
private theorem exists_pow_pos_empty (hG : G.Connected) (hq : IsKernel G q) (hr : 0 < r) :
    ∀ S : Finset V, S ≠ univ → ∃ n, 0 < (transitionMatrix G q r ^ n) S ∅ := by
  have hnn := transitionMatrix_nonneg hq hr (G := G)
  intro S
  induction h : #S using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    intro hSU
    by_cases hS0 : S = ∅
    · exact ⟨0, by simp [hS0]⟩
    obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr hS0
    obtain ⟨u, hu⟩ : ∃ u, u ∉ S := by
      by_contra hc
      push Not at hc
      exact hSU (eq_univ_of_forall hc)
    obtain ⟨x, hx, y, hy, hxy⟩ := hG.preconnected.exists_adj_of_mem_of_notMem
      (s := (S : Set V)) (mem_coe.mpr hw) (by simpa using hu)
    have hy' : y ∉ S := by simpa using hy
    have hlt : #(S.erase x) < k := by rw [← h]; exact card_erase_lt_of_mem (by simpa using hx)
    obtain ⟨n, hn⟩ := ih _ hlt (S.erase x) rfl (fun h' => by
      have := h' ▸ mem_univ y
      exact hy' (mem_of_mem_erase this))
    exact ⟨n + 1, pow_succ_apply_pos hnn (transitionMatrix_erase_pos hq hr hy' hxy.symm) hn⟩

-- On a connected graph, every nonempty set reaches `V` when, for every edge `v w`, the kernel
-- gives positive weight to some set of neighbours of `v` that contains `w`.
private theorem exists_pow_pos_univ_of {P : Matrix (Finset V) (Finset V) ℝ} (hG : G.Connected)
    (hnn : ∀ S T, 0 ≤ P S T) (hspread : Spreads G q)
    (hstep : ∀ S x A, x ∈ S → A ⊆ G.neighborFinset x → 0 < q x A → 0 < P S (S ∪ A)) :
    ∀ S : Finset V, S ≠ ∅ → ∃ n, 0 < (P ^ n) S univ := by
  intro S
  induction h : #Sᶜ using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    intro hS0
    by_cases hSU : S = univ
    · exact ⟨0, by simp [hSU]⟩
    obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr hS0
    obtain ⟨u, hu⟩ : ∃ u, u ∉ S := by
      by_contra hc
      push Not at hc
      exact hSU (eq_univ_of_forall hc)
    obtain ⟨x, hx, y, hy, hxy⟩ := hG.preconnected.exists_adj_of_mem_of_notMem
      (s := (S : Set V)) (mem_coe.mpr hw) (by simpa using hu)
    have hx' : x ∈ S := by simpa using hx
    have hy' : y ∉ S := by simpa using hy
    obtain ⟨A, hA, hyA, hqA⟩ := hspread x y hxy
    have hlt : #(S ∪ A)ᶜ < k := by
      rw [← h]
      refine card_lt_card ⟨compl_subset_compl.mpr subset_union_left, fun hsub => ?_⟩
      have hyc : y ∈ Sᶜ := mem_compl.mpr hy'
      have := hsub hyc
      simp only [mem_compl, mem_union, not_or] at this
      exact this.2 hyA
    obtain ⟨n, hn⟩ := ih _ hlt (S ∪ A) rfl (fun h' => by
      have : w ∈ S ∪ A := mem_union_left _ hw
      rw [h'] at this
      exact notMem_empty w this)
    exact ⟨n + 1, pow_succ_apply_pos hnn (hstep S x A hx' hA hqA) hn⟩

private theorem exists_pow_pos_univ (hG : G.Connected) (hq : IsKernel G q) (hr : 0 < r)
    (hspread : Spreads G q) :
    ∀ S : Finset V, S ≠ ∅ → ∃ n, 0 < (transitionMatrix G q r ^ n) S univ :=
  exists_pow_pos_univ_of hG (transitionMatrix_nonneg hq hr) hspread
    fun _ _ _ hx hA hqA => transitionMatrix_union_pos hq hr hx hA hqA

-- On a connected graph the process is a good chain.
theorem transitionMatrix_isGood [Nonempty V] (hG : G.Connected) (hq : IsKernel G q) (hr : 0 < r) :
    IsGood (transitionMatrix G q r) := by
  refine ⟨transitionMatrix_mem_rowStochastic hq hr, transitionMatrix_empty hq hr,
    transitionMatrix_univ hq hr, fun S _ hSU => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_pos_empty hG hq hr S hSU
  exact ⟨n, ∅, mem_insert_self _ _, hn⟩

end Reach

/-! ### Absorption and fixation times through the first-step equations -/

section Times

variable {P : Matrix (Finset V) (Finset V) ℝ}

omit [DecidableEq V] in
-- The number of mutant sets is `M + 1` with `M = 2 ^ |V| - 1`.
private theorem card_finset_eq : Fintype.card (Finset V) = (2 ^ Fintype.card V - 1) + 1 := by
  rw [Fintype.card_finset]
  have := Nat.one_le_two_pow (n := Fintype.card V)
  omega

-- An enumeration of the mutant sets with `∅` first and `V` last.
private noncomputable def enum : Finset V ≃ Fin ((2 ^ Fintype.card V - 1) + 1) :=
  let e0 := Fintype.equivFinOfCardEq (card_finset_eq (V := V))
  let e1 := e0.trans (Equiv.swap (e0 ∅) 0)
  e1.trans (Equiv.swap (e1 univ) (Fin.last _))

omit [DecidableEq V] in
private theorem last_ne_zero [Nonempty V] :
    (Fin.last (2 ^ Fintype.card V - 1) : Fin ((2 ^ Fintype.card V - 1) + 1)) ≠ 0 := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have h2 : 2 ≤ 2 ^ Fintype.card V := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Fintype.card V := Nat.pow_le_pow_right (by norm_num) h1
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_last, Fin.val_zero] at this
  omega

omit [DecidableEq V] in
private theorem enum_empty [Nonempty V] : enum (V := V) ∅ = 0 := by
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  simp only [enum, Equiv.trans_apply, Equiv.swap_apply_left]
  rw [Equiv.swap_apply_of_ne_of_ne]
  · intro h
    have := (Fintype.equivFinOfCardEq (card_finset_eq (V := V))).injective
    apply hne
    apply ((Fintype.equivFinOfCardEq (card_finset_eq (V := V))).trans
      (Equiv.swap ((Fintype.equivFinOfCardEq (card_finset_eq (V := V))) ∅) 0)).injective
    simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    exact h
  · exact (last_ne_zero (V := V)).symm

omit [DecidableEq V] in
private theorem enum_univ : enum (V := V) univ = Fin.last _ := by
  simp only [enum, Equiv.trans_apply, Equiv.swap_apply_left]

-- The stochastic matrix on `{0, …, M}` that `P` becomes through the enumeration.
private noncomputable def toStochastic (hP : P ∈ Matrix.rowStochastic ℝ (Finset V)) :
    StochasticMatrix (2 ^ Fintype.card V - 1) where
  prob i j := P (enum.symm i) (enum.symm j)
  nonneg i j := Matrix.nonneg_of_mem_rowStochastic hP
  row_sum i := by
    rw [Equiv.sum_comp enum.symm (fun T => P (enum.symm i) T)]
    exact Matrix.sum_row_of_mem_rowStochastic hP _

private theorem toStochastic_matPow (hP : P ∈ Matrix.rowStochastic ℝ (Finset V)) (n : ℕ)
    (i j : Fin ((2 ^ Fintype.card V - 1) + 1)) :
    (toStochastic hP).matPow n i j = (P ^ n) (enum.symm i) (enum.symm j) := by
  induction n generalizing i with
  | zero =>
    simp only [StochasticMatrix.matPow, pow_zero, Matrix.one_apply, enum.symm.injective.eq_iff]
  | succ n ih =>
    simp only [StochasticMatrix.matPow, ih, pow_succ', Matrix.mul_apply]
    exact Equiv.sum_comp enum.symm (fun T => P (enum.symm i) T * (P ^ n) T (enum.symm j))

private theorem toStochastic_isAbsorbing (hP : P ∈ Matrix.rowStochastic ℝ (Finset V)) {S : Finset V}
    (hS : P S S = 1) : (toStochastic hP).IsAbsorbing (enum S) := by
  intro j
  simp only [toStochastic, Equiv.symm_apply_apply]
  rw [Matrix.apply_of_absorbing hP hS]
  simp only [enum.symm_apply_eq]

-- Absorption time from the first-step equations: for a stochastic matrix `P` under which `∅` and
-- `V` are absorbing and every other set reaches `∅` or `V`, if `u` vanishes at `∅` and `V` and
-- `u S = 1 + ∑_T P(S, T) u T` for every other set `S`, then the series that defines
-- `absorptionTime P S` converges to `u S`.
private theorem hasSum_absorptionTime [Nonempty V] (hP : P ∈ Matrix.rowStochastic ℝ (Finset V))
    (h0 : P ∅ ∅ = 1) (hV : P univ univ = 1)
    (hreach : ∀ S, S ≠ ∅ → S ≠ univ → ∃ n, ∃ b ∈ ({∅, univ} : Finset (Finset V)), 0 < (P ^ n) S b)
    {u : Finset V → ℝ} (hu0 : u ∅ = 0) (huV : u univ = 0)
    (hu : ∀ S, S ≠ ∅ → S ≠ univ → u S = 1 + ∑ T, P S T * u T) (S : Finset V) :
    HasSum (fun t : ℕ => 1 - (P ^ t) S ∅ - (P ^ t) S univ) (u S) := by
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  set Q := toStochastic hP
  have hM : 2 ^ Fintype.card V - 1 ≠ 0 := by
    intro h
    have := last_ne_zero (V := V)
    apply this
    ext
    simp [h]
  have hQ0 : Q.IsAbsorbing 0 := by
    have := toStochastic_isAbsorbing hP h0
    rwa [enum_empty] at this
  have hQl : Q.IsAbsorbing (Fin.last _) := by
    have := toStochastic_isAbsorbing hP hV
    rwa [enum_univ] at this
  have hsymm0 : enum.symm (0 : Fin ((2 ^ Fintype.card V - 1) + 1)) = (∅ : Finset V) := by
    rw [Equiv.symm_apply_eq, enum_empty]
  have hsymml : enum.symm (Fin.last (2 ^ Fintype.card V - 1)) = (univ : Finset V) := by
    rw [Equiv.symm_apply_eq, enum_univ]
  -- absorption is certain
  have hcert : ∀ T : Finset V, Tendsto (fun t => (P ^ t) T ∅ + (P ^ t) T univ) atTop (𝓝 1) := by
    intro T
    have hsum := Matrix.sum_limUnder_pow_apply_eq_one hP (B := {∅, univ})
      (fun b hb => by rcases mem_insert.mp hb with rfl | hb; · exact h0
                      · rw [mem_singleton.mp hb]; exact hV)
      (fun x hx => hreach x (fun h => hx (by simp [h])) (fun h => hx (by simp [h]))) T
    rw [sum_pair hne] at hsum
    rw [← hsum]
    exact (Matrix.tendsto_pow_apply_of_absorbing hP h0 T).add
      (Matrix.tendsto_pow_apply_of_absorbing hP hV T)
  have habs : ∀ i, Tendsto (fun t => Q.matPow t i 0 + Q.matPow t i (Fin.last _)) atTop (𝓝 1) := by
    intro i
    simp only [Q, toStochastic_matPow, hsymm0, hsymml]
    exact hcert _
  have h := Q.hasSum_absorptionTail hM hQ0 hQl habs (u := fun i => u (enum.symm i))
    (by simp [hsymm0, hu0]) (by simp [hsymml, huV]) (fun i hi0 hil => by
      have h1 : enum.symm i ≠ ∅ := fun h => hi0 (by rw [← hsymm0] at h; exact enum.symm.injective h)
      have h2 : enum.symm i ≠ univ := fun h => hil (by
        rw [← hsymml] at h; exact enum.symm.injective h)
      rw [hu _ h1 h2]
      congr 1
      simp only [Q, toStochastic]
      exact (Equiv.sum_comp enum.symm (fun T => P (enum.symm i) T * u T)).symm) (enum S)
  simpa [Q, toStochastic_matPow, hsymm0, hsymml] using h

-- Fixation time from the first-step equations: for `P` as above and `Φ_S` the fixation
-- probability, if `θ` vanishes at `∅` and `V` and `θ S = Φ_S + ∑_T P(S, T) θ T` for every other
-- set `S`, then the series that defines `fixationTime P S` converges to `θ S / Φ_S` when
-- `Φ_S ≠ 0`.
theorem hasSum_fixationTime [Nonempty V] (hP : P ∈ Matrix.rowStochastic ℝ (Finset V))
    (h0 : P ∅ ∅ = 1) (hV : P univ univ = 1)
    (hreach : ∀ S, S ≠ ∅ → S ≠ univ → ∃ n, ∃ b ∈ ({∅, univ} : Finset (Finset V)), 0 < (P ^ n) S b)
    {θ : Finset V → ℝ} (hθ0 : θ ∅ = 0) (hθV : θ univ = 0)
    (hθ : ∀ S, S ≠ ∅ → S ≠ univ → θ S = fixationProbFrom P S + ∑ T, P S T * θ T) {S : Finset V}
    (hS : fixationProbFrom P S ≠ 0) :
    HasSum (fun t : ℕ => 1 - (P ^ t) S univ / fixationProbFrom P S)
      (θ S / fixationProbFrom P S) := by
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  set Q := toStochastic hP
  have hQ0 : Q.IsAbsorbing 0 := by
    have := toStochastic_isAbsorbing hP h0
    rwa [enum_empty] at this
  have hQl : Q.IsAbsorbing (Fin.last _) := by
    have := toStochastic_isAbsorbing hP hV
    rwa [enum_univ] at this
  have hsymm0 : enum.symm (0 : Fin ((2 ^ Fintype.card V - 1) + 1)) = (∅ : Finset V) := by
    rw [Equiv.symm_apply_eq, enum_empty]
  have hsymml : enum.symm (Fin.last (2 ^ Fintype.card V - 1)) = (univ : Finset V) := by
    rw [Equiv.symm_apply_eq, enum_univ]
  have hcert : ∀ T : Finset V, Tendsto (fun t => (P ^ t) T univ + (P ^ t) T ∅) atTop (𝓝 1) := by
    intro T
    have hsum := Matrix.sum_limUnder_pow_apply_eq_one hP (B := {∅, univ})
      (fun b hb => by rcases mem_insert.mp hb with rfl | hb; · exact h0
                      · rw [mem_singleton.mp hb]; exact hV)
      (fun x hx => hreach x (fun h => hx (by simp [h])) (fun h => hx (by simp [h]))) T
    rw [sum_pair hne, add_comm] at hsum
    rw [← hsum]
    exact (Matrix.tendsto_pow_apply_of_absorbing hP hV T).add
      (Matrix.tendsto_pow_apply_of_absorbing hP h0 T)
  have habs : ∀ i, Tendsto (fun t => Q.matPow t i (Fin.last _) + Q.matPow t i 0) atTop
      (𝓝 1) := by
    intro i
    simp only [Q, toStochastic_matPow, hsymm0, hsymml]
    exact hcert _
  have hπ : ∀ i, Tendsto (fun t => Q.matPow t i (Fin.last _)) atTop
      (𝓝 (fixationProbFrom P (enum.symm i))) := by
    intro i
    simp only [Q, toStochastic_matPow, hsymml]
    exact Matrix.tendsto_pow_apply_of_absorbing hP hV _
  have hlast0 : (Fin.last (2 ^ Fintype.card V - 1)) ≠ 0 := last_ne_zero
  have h := Q.hasSum_condAbsorptionTail hlast0 hQl hQ0 habs hπ (θ := fun i => θ (enum.symm i))
    (by simp [hsymml, hθV]) (by simp [hsymm0, hθ0]) (fun j hjl hj0 => by
      have h1 : enum.symm j ≠ ∅ := fun h => hj0 (by rw [← hsymm0] at h; exact enum.symm.injective h)
      have h2 : enum.symm j ≠ univ := fun h => hjl (by
        rw [← hsymml] at h; exact enum.symm.injective h)
      rw [hθ _ h1 h2]
      congr 1
      simp only [Q, toStochastic]
      exact (Equiv.sum_comp enum.symm (fun T => P (enum.symm j) T * θ T)).symm) (enum S)
  simp only [Q, toStochastic_matPow, hsymml, Equiv.symm_apply_apply] at h
  refine (h.div_const (fixationProbFrom P S)).congr_fun fun t => ?_
  field_simp

end Times

/-! ### Fixation probabilities and times as solutions of a linear system -/

section Linear

-- The matrix of the first-step equations: the identity at `∅` and `V`, and `δ - P` on the columns
-- of the other sets elsewhere.
private noncomputable def fsMatrix (P : Matrix (Finset V) (Finset V) ℝ) :
    Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun S T => if S = ∅ ∨ S = univ then (if S = T then 1 else 0)
    else (if S = T then 1 else 0) - (if T = ∅ ∨ T = univ then 0 else P S T)

-- The right-hand sides of the three systems.
private noncomputable def rhsFix (P : Matrix (Finset V) (Finset V) ℝ) : Finset V → ℝ :=
  fun S => if S = ∅ ∨ S = univ then (if S = univ then 1 else 0) else P S univ

private def rhsAbs : Finset V → ℝ := fun S => if S = ∅ ∨ S = univ then 0 else 1

private def rhsCond (φ : Finset V → ℝ) : Finset V → ℝ :=
  fun S => if S = ∅ ∨ S = univ then 0 else φ S

variable {P : Matrix (Finset V) (Finset V) ℝ}

private theorem fsMatrix_mulVec (v : Finset V → ℝ) (S : Finset V) :
    (fsMatrix P *ᵥ v) S = if S = ∅ ∨ S = univ then v S
      else v S - ∑ T, (if T = ∅ ∨ T = univ then 0 else P S T * v T) := by
  by_cases hS : S = ∅ ∨ S = univ
  · simp [fsMatrix, Matrix.mulVec, dotProduct, hS]
  · simp [fsMatrix, Matrix.mulVec, dotProduct, hS, sub_mul, sum_sub_distrib, ite_mul]

omit [DecidableEq V] in
-- Splitting a sum over the mutant sets into the sets other than `∅` and `V`, and these two.
private theorem sum_split_ends [Nonempty V] [DecidableEq V] (f : Finset V → ℝ) :
    ∑ T, f T = ∑ T, (if T = ∅ ∨ T = univ then 0 else f T) + f ∅ + f univ := by
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  have hsplit : ∑ T, f T = ∑ T, (if T = ∅ ∨ T = univ then 0 else f T) +
      ∑ T, (if T = ∅ ∨ T = univ then f T else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun T _ => by split_ifs <;> ring
  have hB : ∑ T, (if T = ∅ ∨ T = univ then f T else 0) = f ∅ + f univ := by
    rw [← sum_filter]
    have : univ.filter (fun T : Finset V => T = ∅ ∨ T = univ) = {∅, univ} := by
      ext T
      simp
    rw [this, sum_pair hne]
  rw [hsplit, hB, add_assoc]

-- The first-step equations at a set other than `∅` and `V`, from the system.
private theorem harmonic_of_fsMatrix [Nonempty V] {v c : Finset V → ℝ} (h : fsMatrix P *ᵥ v = c)
    {S : Finset V} (hS : ¬(S = ∅ ∨ S = univ)) :
    v S = c S + ∑ T, P S T * v T - P S ∅ * v ∅ - P S univ * v univ := by
  have h1 := congrFun h S
  rw [fsMatrix_mulVec, ite_eq_right_of_eq_false _ _ (eq_false hS)] at h1
  have h2 := sum_split_ends (fun T => P S T * v T)
  have h3 : ∑ T, (if T = ∅ ∨ T = univ then 0 else P S T * v T) =
      ∑ T, (if T = ∅ ∨ T = univ then (0 : ℝ) else P S T * v T) := rfl
  linarith

private theorem ends_of_fsMatrix {v c : Finset V → ℝ} (h : fsMatrix P *ᵥ v = c) {S : Finset V}
    (hS : S = ∅ ∨ S = univ) : v S = c S := by
  have h1 := congrFun h S
  rwa [fsMatrix_mulVec, ite_eq_left_of_eq_true _ _ (eq_true hS)] at h1

-- For a good chain the system is nonsingular.
private theorem fsMatrix_det_ne_zero [Nonempty V] (hP : IsGood P) : (fsMatrix P).det ≠ 0 := by
  obtain ⟨hst, h0, hV, hreach⟩ := hP
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv0
  have hB : ∀ S, S = ∅ ∨ S = univ → v S = 0 := fun S hS => by
    simpa using ends_of_fsMatrix hv hS
  funext S
  refine Matrix.eq_of_harmonic hst (B := {T | T = ∅ ∨ T = univ}) (fun T hT => ?_)
    (f := v) (g := fun _ => 0) (fun T hT => ?_) (fun _ _ => by simp) (fun T hT => hB T hT) S
  · obtain ⟨n, b, hb, hpos⟩ := hreach T (fun h => hT (Or.inl h)) (fun h => hT (Or.inr h))
    exact ⟨n, b, by simpa using hb, hpos⟩
  · have := harmonic_of_fsMatrix hv hT
    rw [hB ∅ (Or.inl rfl), hB univ (Or.inr rfl)] at this
    simpa using this

-- A solution of the system for the fixation probabilities is the fixation probability.
private theorem fixationProbFrom_eq_of_fsMatrix [Nonempty V] (hP : IsGood P) {v : Finset V → ℝ}
    (h : fsMatrix P *ᵥ v = rhsFix P) (S : Finset V) : fixationProbFrom P S = v S := by
  obtain ⟨hst, h0, hV, hreach⟩ := hP
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  have hv0 : v ∅ = 0 := by
    have := ends_of_fsMatrix h (Or.inl rfl)
    simpa [rhsFix, hne] using this
  have hvV : v univ = 1 := by
    have := ends_of_fsMatrix h (Or.inr rfl)
    simpa [rhsFix] using this
  refine Matrix.limUnder_pow_apply_eq_of_harmonic hst (B := {T | T = ∅ ∨ T = univ})
    (fun b hb => by rcases hb with rfl | rfl; · exact h0
                    · exact hV) (fun T hT => ?_) (Or.inr rfl) (fun T hT => ?_) hvV
    (fun b hb hbV => ?_) S
  · obtain ⟨n, b, hb, hpos⟩ := hreach T (fun h => hT (Or.inl h)) (fun h => hT (Or.inr h))
    exact ⟨n, b, by simpa using hb, hpos⟩
  · have hT' : ¬(T = ∅ ∨ T = univ) := hT
    have := harmonic_of_fsMatrix h hT'
    rw [hv0, hvV] at this
    simp only [rhsFix, ite_eq_right_of_eq_false _ _ (eq_false hT')] at this
    linarith
  · rcases hb with rfl | rfl
    · exact hv0
    · exact absurd rfl hbV

-- A solution of the system for the absorption times is the absorption time.
private theorem absorptionTime_eq_of_fsMatrix [Nonempty V] (hP : IsGood P) {v : Finset V → ℝ}
    (h : fsMatrix P *ᵥ v = rhsAbs) (S : Finset V) : absorptionTime P S = v S := by
  obtain ⟨hst, h0, hV, hreach⟩ := hP
  have hv0 : v ∅ = 0 := by simpa [rhsAbs] using ends_of_fsMatrix h (Or.inl rfl)
  have hvV : v univ = 0 := by simpa [rhsAbs] using ends_of_fsMatrix h (Or.inr rfl)
  refine (hasSum_absorptionTime hst h0 hV hreach hv0 hvV (fun T h1 h2 => ?_) S).tsum_eq
  have hT : ¬(T = ∅ ∨ T = univ) := by tauto
  have := harmonic_of_fsMatrix h hT
  rw [hv0, hvV] at this
  simp only [rhsAbs, ite_eq_right_of_eq_false _ _ (eq_false hT)] at this
  linarith

-- A solution of the system for the fixation times gives the fixation time.
private theorem fixationTime_eq_of_fsMatrix [Nonempty V] (hP : IsGood P) {v : Finset V → ℝ}
    (h : fsMatrix P *ᵥ v = rhsCond (fun T => fixationProbFrom P T)) {S : Finset V}
    (hS : fixationProbFrom P S ≠ 0) : fixationTime P S = v S / fixationProbFrom P S := by
  obtain ⟨hst, h0, hV, hreach⟩ := hP
  have hv0 : v ∅ = 0 := by simpa [rhsCond] using ends_of_fsMatrix h (Or.inl rfl)
  have hvV : v univ = 0 := by simpa [rhsCond] using ends_of_fsMatrix h (Or.inr rfl)
  refine (hasSum_fixationTime hst h0 hV hreach hv0 hvV (fun T h1 h2 => ?_) hS).tsum_eq
  have hT : ¬(T = ∅ ∨ T = univ) := by tauto
  have := harmonic_of_fsMatrix h hT
  rw [hv0, hvV] at this
  simp only [rhsCond, ite_eq_right_of_eq_false _ _ (eq_false hT)] at this
  linarith

-- On a set `C` of sets that the chain does not leave except to `∅` or `V`, a solution of the
-- first-step equations of the absorption time is the absorption time.
theorem absorptionTime_eq_of_closed [Nonempty V] (hP : IsGood P) {C : Set (Finset V)}
    (hC : ∀ S ∈ C, ¬(S = ∅ ∨ S = univ))
    (hclosed : ∀ S ∈ C, ∀ T, P S T ≠ 0 → T ∈ C ∨ T = ∅ ∨ T = univ) {u : Finset V → ℝ}
    (hu0 : u ∅ = 0) (huV : u univ = 0) (hu : ∀ S ∈ C, u S = 1 + ∑ T, P S T * u T) {S : Finset V}
    (hS : S ∈ C) : absorptionTime P S = u S := by
  classical
  have hdet := fsMatrix_det_ne_zero hP
  set τ := (fsMatrix P)⁻¹ *ᵥ rhsAbs with hτ
  have hsys : fsMatrix P *ᵥ τ = rhsAbs := by
    rw [hτ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hτS : ∀ T, absorptionTime P T = τ T := fun T => absorptionTime_eq_of_fsMatrix hP hsys T
  have hτ0 : τ ∅ = 0 := by simpa [rhsAbs] using ends_of_fsMatrix hsys (Or.inl rfl)
  have hτV : τ univ = 0 := by simpa [rhsAbs] using ends_of_fsMatrix hsys (Or.inr rfl)
  have hτh : ∀ T, ¬(T = ∅ ∨ T = univ) → τ T = 1 + ∑ U, P T U * τ U := fun T hT => by
    have := harmonic_of_fsMatrix hsys hT
    rw [hτ0, hτV] at this
    simp only [rhsAbs, ite_eq_right_of_eq_false _ _ (eq_false hT)] at this
    linarith
  obtain ⟨hst, -, -, hreach⟩ := hP
  set d := fun T => if T ∈ C then u T - τ T else 0 with hd
  have hdh : ∀ T ∉ Cᶜ, d T = ∑ U, P T U * d U := by
    intro T hT
    have hTC : T ∈ C := by simpa using hT
    simp only [hd, hTC, ↓reduceIte]
    rw [hu T hTC, hτh T (hC T hTC)]
    have : ∀ U, P T U * u U - P T U * τ U = P T U * d U := fun U => by
      by_cases hPU : P T U = 0
      · simp [hPU]
      · rcases hclosed T hTC U hPU with hU | hU | hU
        · simp [hd, hU, mul_sub]
        · subst hU
          have hn : (∅ : Finset V) ∉ C := fun h => hC ∅ h (Or.inl rfl)
          simp [hd, hn, hu0, hτ0]
        · subst hU
          have hn : (univ : Finset V) ∉ C := fun h => hC univ h (Or.inr rfl)
          simp [hd, hn, huV, hτV]
    rw [← sum_congr rfl fun U _ => this U, sum_sub_distrib]
    ring
  have hzero := Matrix.eq_of_harmonic hst (B := Cᶜ) (fun T hT => ?_) (f := d) (g := fun _ => 0)
    hdh (fun _ _ => by simp) (fun T hT => by simp [hd, show T ∉ C from hT]) S
  · rw [hτS S]
    simp only [hd, hS, ↓reduceIte] at hzero
    linarith
  · have hTC : T ∈ C := by simpa using hT
    obtain ⟨n, b, hb, hpos⟩ := hreach T (fun h => hC T hTC (Or.inl h))
      (fun h => hC T hTC (Or.inr h))
    refine ⟨n, b, ?_, hpos⟩
    rcases mem_insert.mp hb with rfl | hb'
    · exact fun h => hC ∅ h (Or.inl rfl)
    · rw [mem_singleton.mp hb']
      exact fun h => hC univ h (Or.inr rfl)

-- Limits of fixation probabilities and times: if the entries of `P i` converge to those of `P₀`
-- along a filter, `P i` is eventually a good chain and the first-step system of `P₀` is
-- nonsingular, then the fixation probabilities, the absorption times and, where the limiting
-- fixation probability is not `0`, the fixation times of `P i` converge to the solutions of the
-- first-step systems of `P₀`.
private theorem tendsto_of_fsMatrix [Nonempty V] {ι : Type*} {l : Filter ι}
    {Q : ι → Matrix (Finset V) (Finset V) ℝ} {P₀ : Matrix (Finset V) (Finset V) ℝ}
    (hQ : ∀ S T, Tendsto (fun i => Q i S T) l (𝓝 (P₀ S T))) (hdet : (fsMatrix P₀).det ≠ 0)
    (hgood : ∀ᶠ i in l, IsGood (Q i)) (S : Finset V) :
    Tendsto (fun i => fixationProbFrom (Q i) S) l
        (𝓝 (((fsMatrix P₀)⁻¹ *ᵥ rhsFix P₀) S)) ∧
      Tendsto (fun i => absorptionTime (Q i) S) l (𝓝 (((fsMatrix P₀)⁻¹ *ᵥ rhsAbs) S)) ∧
      (((fsMatrix P₀)⁻¹ *ᵥ rhsFix P₀) S ≠ 0 →
        Tendsto (fun i => fixationTime (Q i) S) l
          (𝓝 (((fsMatrix P₀)⁻¹ *ᵥ rhsCond ((fsMatrix P₀)⁻¹ *ᵥ rhsFix P₀)) S /
            ((fsMatrix P₀)⁻¹ *ᵥ rhsFix P₀) S))) := by
  -- the matrices of the systems and their inverses converge
  have hfs : Tendsto (fun i => fsMatrix (Q i)) l (𝓝 (fsMatrix P₀)) := by
    refine tendsto_pi_nhds.mpr fun S' => tendsto_pi_nhds.mpr fun T => ?_
    simp only [fsMatrix, Matrix.of_apply]
    by_cases hS' : S' = ∅ ∨ S' = univ
    · simp only [hS', ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hS', ↓reduceIte]
      refine tendsto_const_nhds.sub ?_
      by_cases hT : T = ∅ ∨ T = univ
      · simp only [hT, ↓reduceIte]
        exact tendsto_const_nhds
      · simp only [hT, ↓reduceIte]
        exact hQ S' T
  have hinv : Tendsto (fun i => (fsMatrix (Q i))⁻¹) l (𝓝 (fsMatrix P₀)⁻¹) := by
    refine ((continuousAt_matrix_inv _ ?_).tendsto).comp hfs
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have hmul : ∀ {c : ι → Finset V → ℝ} {c₀ : Finset V → ℝ}, Tendsto c l (𝓝 c₀) →
      Tendsto (fun i => (fsMatrix (Q i))⁻¹ *ᵥ c i) l (𝓝 ((fsMatrix P₀)⁻¹ *ᵥ c₀)) := by
    intro c c₀ hc
    exact ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp (hinv.prodMk_nhds hc)
  -- the right-hand sides converge
  have hrF : Tendsto (fun i => rhsFix (Q i)) l (𝓝 (rhsFix P₀)) := by
    refine tendsto_pi_nhds.mpr fun S' => ?_
    simp only [rhsFix]
    by_cases hS' : S' = ∅ ∨ S' = univ
    · simp only [hS', ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hS', ↓reduceIte]
      exact hQ S' univ
  have hF := hmul hrF
  have hA := hmul (c := fun _ => rhsAbs) tendsto_const_nhds
  have hrC : Tendsto (fun i => rhsCond ((fsMatrix (Q i))⁻¹ *ᵥ rhsFix (Q i))) l
      (𝓝 (rhsCond ((fsMatrix P₀)⁻¹ *ᵥ rhsFix P₀))) := by
    refine tendsto_pi_nhds.mpr fun S' => ?_
    simp only [rhsCond]
    by_cases hS' : S' = ∅ ∨ S' = univ
    · simp only [hS', ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hS', ↓reduceIte]
      exact (continuous_apply S').continuousAt.tendsto.comp hF
  have hC := hmul hrC
  -- eventually the quantities are the solutions
  have hsolve : ∀ i, IsGood (Q i) → ∀ c, fsMatrix (Q i) *ᵥ ((fsMatrix (Q i))⁻¹ *ᵥ c) = c := by
    intro i hi c
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (fsMatrix_det_ne_zero hi)), Matrix.one_mulVec]
  have hevF : ∀ᶠ i in l, ∀ T, fixationProbFrom (Q i) T =
      ((fsMatrix (Q i))⁻¹ *ᵥ rhsFix (Q i)) T :=
    hgood.mono fun i hi T => fixationProbFrom_eq_of_fsMatrix hi (hsolve i hi _) T
  refine ⟨?_, ?_, fun hne => ?_⟩
  · exact ((continuous_apply S).continuousAt.tendsto.comp hF).congr'
      (hevF.mono fun i hi => (hi S).symm)
  · exact ((continuous_apply S).continuousAt.tendsto.comp hA).congr'
      (hgood.mono fun i hi => (absorptionTime_eq_of_fsMatrix hi (hsolve i hi _) S).symm)
  · have hlimF := (continuous_apply S).continuousAt.tendsto.comp hF
    have hev2 : ∀ᶠ i in l, ((fsMatrix (Q i))⁻¹ *ᵥ rhsFix (Q i)) S ≠ 0 :=
      hlimF.eventually_ne hne
    refine (((continuous_apply S).continuousAt.tendsto.comp hC).div hlimF hne).congr' ?_
    filter_upwards [hgood, hevF, hev2] with i hi hiF hi2
    have hFS : fixationProbFrom (Q i) S ≠ 0 := by rw [hiF S]; exact hi2
    have hrw : rhsCond (fun T => fixationProbFrom (Q i) T) =
        rhsCond ((fsMatrix (Q i))⁻¹ *ᵥ rhsFix (Q i)) := by
      funext T
      simp only [rhsCond, hiF T]
    rw [fixationTime_eq_of_fsMatrix hi (v := (fsMatrix (Q i))⁻¹ *ᵥ
      rhsCond ((fsMatrix (Q i))⁻¹ *ᵥ rhsFix (Q i))) (by rw [hsolve i hi, hrw]) hFS, hiF S]
    rfl

end Linear

/-! ### The Moran process as a kernel -/

-- The Moran kernel: a reproducing mutant at `v` turns one uniformly random neighbour into a mutant.
noncomputable def moranKernel (v : V) (A : Finset V) : ℝ :=
  ∑ u, dispersal G v u * (if A = {u} then 1 else 0)

section MoranKernel

variable {G}

-- Without isolated vertices, the Moran weights form a kernel.
theorem moranKernel_isKernel (hdeg : ∀ v, G.degree v ≠ 0) : IsKernel G (moranKernel G) := by
  refine ⟨fun v A => sum_nonneg fun u _ => mul_nonneg (dispersal_nonneg (G := G) v u)
    (by split_ifs <;> norm_num), fun v => ?_⟩
  unfold moranKernel
  rw [sum_comm]
  have h : ∀ u, ∑ A ∈ (G.neighborFinset v).powerset, dispersal G v u * (if A = {u} then 1 else 0)
      = dispersal G v u := by
    intro u
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_powerset, singleton_subset_iff]
    split_ifs with hu
    · rfl
    · have huv : ¬G.Adj v u := fun h => hu ((G.mem_neighborFinset v u).mpr h)
      by_cases hvu : v = u
      · subst hvu
        simp [dispersal, hdeg v]
      · exact (Domains.Biology.Ecology.BirthDeathMoran.dispersal_eq_zero (G := G) hvu huv).symm
  rw [sum_congr rfl fun u _ => h u, sum_dispersal (G := G)]

-- The Moran kernel gives positive weight to each single neighbour.
theorem moranKernel_spreads : Spreads G (moranKernel G) := by
  intro v w hvw
  refine ⟨{w}, singleton_subset_iff.mpr ((G.mem_neighborFinset v w).mpr hvw), mem_singleton_self w,
    ?_⟩
  unfold moranKernel
  rw [sum_eq_single w (fun u _ hu => by simp [Ne.symm hu, singleton_inj]) (by simp)]
  simpa using dispersal_pos_of_adj (G := G) hvw

-- With no isolated vertex, the process with the Moran kernel is the birth-death Moran process.
theorem transitionMatrix_moranKernel (hdeg : ∀ v, G.degree v ≠ 0) (r : ℝ) :
    transitionMatrix G (moranKernel G) r =
      Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1) := by
  ext S T
  simp only [transitionMatrix, Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix,
    Matrix.of_apply]
  have hfit : ∀ u, Domains.Biology.Ecology.BirthDeathMoran.fitness (fun _ => r) (fun _ => 1) S u =
      fitness r S u := fun u => by
    simp [Domains.Biology.Ecology.BirthDeathMoran.fitness, fitness]
  simp only [hfit]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceIte, Domains.Biology.Ecology.DeathBirthMoran.replace]
    have key : ∑ A ∈ (G.neighborFinset v).powerset,
        moranKernel G v A * (if S ∪ A = T then 1 else 0) =
          ∑ u, dispersal G v u * (if insert u S = T then 1 else 0) := by
      unfold moranKernel
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      have hA : ∀ A, dispersal G v u * (if A = {u} then (1 : ℝ) else 0) *
          (if S ∪ A = T then 1 else 0) =
          if A = {u} then dispersal G v u * (if S ∪ {u} = T then 1 else 0) else 0 := by
        intro A
        split_ifs with h1 h2 h3 <;> simp_all
      rw [sum_congr rfl fun A _ => hA A, sum_ite_eq']
      simp only [mem_powerset, singleton_subset_iff, union_singleton]
      by_cases hu : u ∈ G.neighborFinset v
      · simp only [hu, ↓reduceIte]
      · have huv : ¬G.Adj v u := fun h => hu ((G.mem_neighborFinset v u).mpr h)
        have hd : dispersal G v u = 0 := by
          by_cases hvu : v = u
          · subst hvu
            simp [dispersal, hdeg v]
          · exact Domains.Biology.Ecology.BirthDeathMoran.dispersal_eq_zero (G := G) hvu huv
        simp [hu, hd]
    rw [key, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    ring
  · simp only [hv, ↓reduceIte, Domains.Biology.Ecology.DeathBirthMoran.replace]
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    split_ifs <;> ring

end MoranKernel

/-! ### The kernels of the two proliferation processes -/

section ProliferationKernels

variable {G}

-- For `p > 0`, the Bernoulli kernel gives positive weight to the whole neighbourhood.
theorem bernoulliKernel_spreads {p : ℝ} (hp : 0 < p) : Spreads G (bernoulliKernel G p) := by
  intro v w hvw
  refine ⟨G.neighborFinset v, subset_refl _, (G.mem_neighborFinset v w).mpr hvw, ?_⟩
  have hne : G.neighborFinset v ≠ ∅ := nonempty_iff_ne_empty.mp
    ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩
  simp [bernoulliKernel, hne, hp]

omit [DecidableEq V] in
private theorem binomialKernel_spreads {p : ℝ} (hp : 0 < p) : Spreads G (binomialKernel G p) := by
  intro v w hvw
  refine ⟨G.neighborFinset v, subset_refl _, (G.mem_neighborFinset v w).mpr hvw, ?_⟩
  simp only [binomialKernel, Nat.sub_self, pow_zero, mul_one]
  positivity

end ProliferationKernels

/-! ### A large mutant fitness -/

-- The chain in which only mutants reproduce: from a nonempty set a uniformly random mutant
-- reproduces with the kernel, and `∅` stays put.
noncomputable def redMatrix (q : V → Finset V → ℝ) : Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun S T => if S = ∅ then (if T = ∅ then 1 else 0)
    else ∑ v ∈ S, (#S : ℝ)⁻¹ *
      ∑ A ∈ (G.neighborFinset v).powerset, q v A * (if S ∪ A = T then 1 else 0)

section Red

variable {G} {q : V → Finset V → ℝ}

omit [DecidableEq V] in
-- The total fitness: `r |S| + (N - |S|)`.
private theorem sum_fitness [DecidableEq V] (r : ℝ) (S : Finset V) :
    ∑ w, fitness r S w = r * #S + (Fintype.card V - #S) := by
  have h : ∀ w, fitness r S w = (if w ∈ S then r else 0) + (if w ∈ S then 0 else 1) := fun w => by
    simp only [fitness]
    split_ifs <;> ring
  simp only [h, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one, filter_not,
    card_sdiff_of_subset (filter_subset _ _)]
  simp only [filter_mem_eq_inter, univ_inter, card_univ]
  rw [Nat.cast_sub (card_le_univ S)]
  ring

-- The selection weights converge to the uniform choice of a mutant as `r → ∞`.
private theorem tendsto_selection (S : Finset V) (hS : S ≠ ∅) (v : V) :
    Tendsto (fun r => fitness r S v / ∑ w, fitness r S w) atTop
      (𝓝 (if v ∈ S then (#S : ℝ)⁻¹ else 0)) := by
  have hk : (0 : ℝ) < #S := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
  simp only [sum_fitness]
  by_cases hv : v ∈ S
  · simp only [fitness, hv, ↓reduceIte]
    have hden : Tendsto (fun r : ℝ => (#S : ℝ) + ((Fintype.card V : ℝ) - #S) / r) atTop
        (𝓝 (#S : ℝ)) := by
      have := (tendsto_const_nhds (x := ((Fintype.card V : ℝ) - #S))).div_atTop tendsto_id
      simpa using this.const_add (#S : ℝ)
    refine (hden.inv₀ hk.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hne : r * #S + ((Fintype.card V : ℝ) - #S) ≠ 0 := by
      have := card_le_univ S
      have : (#S : ℝ) ≤ Fintype.card V := by exact_mod_cast this
      nlinarith
    have h1 : (#S : ℝ) + ((Fintype.card V : ℝ) - #S) / r =
        (r * #S + ((Fintype.card V : ℝ) - #S)) / r := by
      rw [add_div, mul_div_assoc, mul_div_cancel₀ _ hr.ne']
    rw [h1, inv_div]
  · simp only [fitness, hv, ↓reduceIte]
    have hlim : Tendsto (fun r : ℝ => (r * #S + ((Fintype.card V : ℝ) - #S))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Tendsto.atTop_add (tendsto_id.atTop_mul_const hk) tendsto_const_nhds)
    refine hlim.congr' ?_
    filter_upwards with r
    rw [one_div]

private theorem tendsto_transitionMatrix_atTop [Nonempty V] (hq : IsKernel G q) (S T : Finset V) :
    Tendsto (fun r => transitionMatrix G q r S T) atTop (𝓝 (redMatrix G q S T)) := by
  by_cases hS : S = ∅
  · subst hS
    have hev : ∀ᶠ r in atTop, transitionMatrix G q r ∅ T = if T = ∅ then 1 else 0 := by
      filter_upwards [eventually_gt_atTop 0] with r hr
      exact Matrix.apply_of_absorbing (transitionMatrix_mem_rowStochastic hq hr)
        (transitionMatrix_empty hq hr) T
    simp only [redMatrix, Matrix.of_apply, ↓reduceIte]
    exact tendsto_const_nhds.congr' (hev.mono fun r hr => hr.symm)
  · simp only [transitionMatrix, redMatrix, Matrix.of_apply, hS, ↓reduceIte]
    have hlim := tendsto_finsetSum (univ : Finset V) fun v _ =>
      (tendsto_selection S hS v).mul (tendsto_const_nhds (x :=
        if v ∈ S then ∑ A ∈ (G.neighborFinset v).powerset, q v A * (if S ∪ A = T then 1 else 0)
        else ∑ u, dispersal G v u * (if S.erase u = T then 1 else 0)))
    have hb : (∑ v, (if v ∈ S then (#S : ℝ)⁻¹ else 0) *
        (if v ∈ S then ∑ A ∈ (G.neighborFinset v).powerset, q v A *
          (if S ∪ A = T then 1 else 0)
        else ∑ u, dispersal G v u * (if S.erase u = T then 1 else 0))) =
        ∑ v ∈ S, (#S : ℝ)⁻¹ * ∑ A ∈ (G.neighborFinset v).powerset, q v A *
          (if S ∪ A = T then 1 else 0) := by
      have : ∀ v, (if v ∈ S then (#S : ℝ)⁻¹ else 0) *
          (if v ∈ S then ∑ A ∈ (G.neighborFinset v).powerset, q v A *
            (if S ∪ A = T then 1 else 0)
          else ∑ u, dispersal G v u * (if S.erase u = T then 1 else 0)) =
          if v ∈ S then (#S : ℝ)⁻¹ * ∑ A ∈ (G.neighborFinset v).powerset, q v A *
            (if S ∪ A = T then 1 else 0) else 0 := fun v => by
        split_ifs <;> ring
      rw [sum_congr rfl fun v _ => this v, sum_ite_mem, univ_inter]
    rw [hb] at hlim
    exact hlim

-- The same limit for a kernel that varies with `r` and converges.
private theorem tendsto_transitionMatrix_atTop_of_tendsto [Nonempty V] {qr : ℝ → V → Finset V → ℝ}
    (hk : ∀ᶠ r in atTop, IsKernel G (qr r)) (hlim : ∀ v A, Tendsto (fun r => qr r v A) atTop
      (𝓝 (q v A))) (S T : Finset V) :
    Tendsto (fun r => transitionMatrix G (qr r) r S T) atTop (𝓝 (redMatrix G q S T)) := by
  by_cases hS : S = ∅
  · subst hS
    have hev : ∀ᶠ r in atTop, transitionMatrix G (qr r) r ∅ T = if T = ∅ then 1 else 0 := by
      filter_upwards [eventually_gt_atTop 0, hk] with r hr hkr
      exact Matrix.apply_of_absorbing (transitionMatrix_mem_rowStochastic hkr hr)
        (transitionMatrix_empty hkr hr) T
    simp only [redMatrix, Matrix.of_apply, ↓reduceIte]
    exact tendsto_const_nhds.congr' (hev.mono fun r hr => hr.symm)
  · simp only [transitionMatrix, redMatrix, Matrix.of_apply, hS, ↓reduceIte]
    have hinner : ∀ v, Tendsto (fun r => if v ∈ S then ∑ A ∈ (G.neighborFinset v).powerset,
        qr r v A * (if S ∪ A = T then 1 else 0)
        else ∑ u, dispersal G v u * (if S.erase u = T then 1 else 0)) atTop
        (𝓝 (if v ∈ S then ∑ A ∈ (G.neighborFinset v).powerset, q v A *
          (if S ∪ A = T then 1 else 0)
        else ∑ u, dispersal G v u * (if S.erase u = T then 1 else 0))) := by
      intro v
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte]
        exact tendsto_finsetSum _ fun A _ => (hlim v A).mul tendsto_const_nhds
      · simp only [hv, ↓reduceIte]
        exact tendsto_const_nhds
    have hlim' := tendsto_finsetSum (univ : Finset V) fun v _ =>
      (tendsto_selection S hS v).mul (hinner v)
    have hb : (∑ v, (if v ∈ S then (#S : ℝ)⁻¹ else 0) *
        (if v ∈ S then ∑ A ∈ (G.neighborFinset v).powerset, q v A *
          (if S ∪ A = T then 1 else 0)
        else ∑ u, dispersal G v u * (if S.erase u = T then 1 else 0))) =
        ∑ v ∈ S, (#S : ℝ)⁻¹ * ∑ A ∈ (G.neighborFinset v).powerset, q v A *
          (if S ∪ A = T then 1 else 0) := by
      have : ∀ v, (if v ∈ S then (#S : ℝ)⁻¹ else 0) *
          (if v ∈ S then ∑ A ∈ (G.neighborFinset v).powerset, q v A *
            (if S ∪ A = T then 1 else 0)
          else ∑ u, dispersal G v u * (if S.erase u = T then 1 else 0)) =
          if v ∈ S then (#S : ℝ)⁻¹ * ∑ A ∈ (G.neighborFinset v).powerset, q v A *
            (if S ∪ A = T then 1 else 0) else 0 := fun v => by
        split_ifs <;> ring
      rw [sum_congr rfl fun v _ => this v, sum_ite_mem, univ_inter]
    rw [hb] at hlim'
    exact hlim'

-- On a connected graph, for a kernel `q` that spreads, the chain in which only mutants reproduce
-- is good.
theorem redMatrix_isGood [Nonempty V] (hG : G.Connected) (hq : IsKernel G q)
    (hspread : Spreads G q) : IsGood (redMatrix G q) := by
  have hnn : ∀ S T, 0 ≤ redMatrix G q S T := fun S T => by
    simp only [redMatrix, Matrix.of_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact sum_nonneg fun v _ => mul_nonneg (by positivity)
        (sum_nonneg fun A _ => mul_nonneg (hq.1 v A) (by split_ifs <;> norm_num))
  have hrow : ∀ S, ∑ T, redMatrix G q S T = 1 := by
    intro S
    simp only [redMatrix, Matrix.of_apply]
    by_cases hS : S = ∅
    · simp [hS]
    · simp only [hS, ↓reduceIte]
      rw [sum_comm]
      have hk : (#S : ℝ) ≠ 0 := by
        exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr hS)).ne'
      have : ∀ v ∈ S, ∑ T, (#S : ℝ)⁻¹ * ∑ A ∈ (G.neighborFinset v).powerset,
          q v A * (if S ∪ A = T then 1 else 0) = (#S : ℝ)⁻¹ := by
        intro v _
        rw [← mul_sum, sum_comm]
        simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
        rw [hq.2 v, mul_one]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk]
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  refine ⟨Matrix.mem_rowStochastic_iff_sum.mpr ⟨hnn, hrow⟩, by simp [redMatrix], ?_,
    fun S hS0 _ => ?_⟩
  · have hU : ∀ A : Finset V, (univ : Finset V) ∪ A = univ := fun A =>
      union_eq_left.mpr (subset_univ A)
    simp only [redMatrix, Matrix.of_apply, hne.symm, ↓reduceIte, hU]
    have hk : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have : ∀ v ∈ (univ : Finset V), (#(univ : Finset V) : ℝ)⁻¹ *
        ∑ A ∈ (G.neighborFinset v).powerset, q v A * (1 : ℝ)
        = (Fintype.card V : ℝ)⁻¹ := by
      intro v _
      simp only [mul_one, hq.2 v, card_univ]
    rw [sum_congr rfl this, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hk]
  · obtain ⟨n, hn⟩ := exists_pow_pos_univ_of (P := redMatrix G q) hG hnn hspread
      (fun S' x A hx hA hqA => by
        have hS' : S' ≠ ∅ := ne_empty_of_mem hx
        simp only [redMatrix, Matrix.of_apply, hS', ↓reduceIte]
        have hterm : ∀ v ∈ S', 0 ≤ (#S' : ℝ)⁻¹ * ∑ B ∈ (G.neighborFinset v).powerset,
            q v B * (if S' ∪ B = S' ∪ A then 1 else 0) := fun v _ => mul_nonneg (by positivity)
          (sum_nonneg fun B _ => mul_nonneg (hq.1 v B) (by split_ifs <;> norm_num))
        refine lt_of_lt_of_le ?_ (single_le_sum hterm hx)
        refine mul_pos (inv_pos.mpr (by exact_mod_cast card_pos.mpr ⟨x, hx⟩)) ?_
        refine lt_of_lt_of_le ?_ (single_le_sum (f := fun B => q x B *
          (if S' ∪ B = S' ∪ A then (1 : ℝ) else 0)) (fun B _ => mul_nonneg (hq.1 x B)
            (by split_ifs <;> norm_num)) (mem_powerset.mpr hA))
        simpa using hqA) S hS0
    exact ⟨n, univ, by simp, hn⟩

-- Under the chain in which only mutants reproduce, `∅` is out of reach of a nonempty set.
private theorem redMatrix_empty_eq_zero {S : Finset V} (hS : S ≠ ∅) : redMatrix G q S ∅ = 0 := by
  simp only [redMatrix, Matrix.of_apply, hS, ↓reduceIte]
  refine sum_eq_zero fun v hv => ?_
  rw [sum_eq_zero fun A _ => ?_, mul_zero]
  have : S ∪ A ≠ ∅ := fun h => by
    have := (union_eq_empty.mp h).1
    exact hS this
  simp [this]

-- Under the chain in which only mutants reproduce, a nonempty set fixes.
private theorem fixationProbFrom_redMatrix [Nonempty V] (hG : G.Connected) (hq : IsKernel G q)
    (hspread : Spreads G q) {S : Finset V} (hS : S ≠ ∅) :
    fixationProbFrom (redMatrix G q) S = 1 := by
  have hgood := redMatrix_isGood hG hq hspread
  obtain ⟨hst, h0, hV, hreach⟩ := hgood
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  have key := Matrix.limUnder_pow_apply_eq_of_harmonic hst (B := {T | T = ∅ ∨ T = univ})
    (fun b hb => by rcases hb with rfl | rfl; · exact h0
                    · exact hV) (fun T hT => ?_) (z := univ) (Or.inr rfl)
    (φ := fun T => if T = ∅ then 0 else 1) (fun T hT => ?_) (by simp [hne.symm])
    (fun b hb hbV => by rcases hb with rfl | rfl; · simp
                        · exact absurd rfl hbV) S
  · have h2 : fixationProbFrom (redMatrix G q) S =
        limUnder atTop fun n => (redMatrix G q ^ n) S univ := rfl
    rw [h2, key]
    simp [hS]
  · obtain ⟨n, b, hb, hpos⟩ := hreach T (fun h => hT (Or.inl h)) (fun h => hT (Or.inr h))
    exact ⟨n, b, by simpa using hb, hpos⟩
  · have hT0 : T ≠ ∅ := fun h => hT (Or.inl h)
    have hφ : ∀ U : Finset V, (if U = ∅ then (0 : ℝ) else 1) = 1 - (if U = ∅ then 1 else 0) :=
      fun U => by split_ifs <;> ring
    simp only [hT0, ↓reduceIte, hφ, mul_sub, mul_one, sum_sub_distrib, mul_ite, mul_zero,
      sum_ite_eq', mem_univ]
    rw [Matrix.sum_row_of_mem_rowStochastic hst T, redMatrix_empty_eq_zero hT0]
    ring

end Red

/-! ### Fixation and absorption for a large mutant fitness -/

section LargeFitness

variable {G}

-- As the mutant fitness grows, fixation becomes certain and the two times have the same limit.
private theorem tendsto_atTop_of_kernel [Nonempty V] {q : V → Finset V → ℝ} (hG : G.Connected)
    (hq : IsKernel G q) (hspread : Spreads G q) {S : Finset V} (hS0 : S ≠ ∅) :
    Tendsto (fun r => fixationProbFrom (transitionMatrix G q r) S) atTop (𝓝 1) ∧
      ∃ L, Tendsto (fun r => absorptionTime (transitionMatrix G q r) S) atTop (𝓝 L) ∧
        Tendsto (fun r => fixationTime (transitionMatrix G q r) S) atTop (𝓝 L) := by
  have hred := redMatrix_isGood hG hq hspread
  have hgood : ∀ᶠ r in atTop, IsGood (transitionMatrix G q r) :=
    (eventually_gt_atTop 0).mono fun r hr => transitionMatrix_isGood hG hq hr
  obtain ⟨hF, hA, hT⟩ := tendsto_of_fsMatrix (tendsto_transitionMatrix_atTop hq)
    (fsMatrix_det_ne_zero hred) hgood S
  have hsolve : ∀ c, fsMatrix (redMatrix G q) *ᵥ ((fsMatrix (redMatrix G q))⁻¹ *ᵥ c) = c := by
    intro c
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (fsMatrix_det_ne_zero hred)), Matrix.one_mulVec]
  have hΦ : ∀ T, ((fsMatrix (redMatrix G q))⁻¹ *ᵥ rhsFix (redMatrix G q)) T =
      fixationProbFrom (redMatrix G q) T := fun T =>
    (fixationProbFrom_eq_of_fsMatrix hred (hsolve _) T).symm
  have hrhs : rhsCond ((fsMatrix (redMatrix G q))⁻¹ *ᵥ rhsFix (redMatrix G q)) = rhsAbs := by
    funext T
    simp only [rhsCond, rhsAbs]
    by_cases hT : T = ∅ ∨ T = univ
    · simp only [hT, ↓reduceIte]
    · simp only [hT, ↓reduceIte]
      rw [hΦ T, fixationProbFrom_redMatrix hG hq hspread (fun h => hT (Or.inl h))]
  have h1 : ((fsMatrix (redMatrix G q))⁻¹ *ᵥ rhsFix (redMatrix G q)) S = 1 := by
    rw [hΦ S, fixationProbFrom_redMatrix hG hq hspread hS0]
  refine ⟨by rwa [h1] at hF, _, hA, ?_⟩
  have := hT (by rw [h1]; exact one_ne_zero)
  rwa [hrhs, h1, div_one] at this

-- For a kernel that varies with `r` and converges to `q`, the absorption and fixation times
-- converge to the absorption time of the process in which only mutants reproduce, with kernel `q`.
theorem tendsto_atTop_of_tendsto_kernel [Nonempty V] {q : V → Finset V → ℝ}
    {qr : ℝ → V → Finset V → ℝ} (hG : G.Connected) (hq : IsKernel G q) (hspread : Spreads G q)
    (hk : ∀ᶠ r in atTop, IsKernel G (qr r))
    (hlim : ∀ v A, Tendsto (fun r => qr r v A) atTop (𝓝 (q v A))) {S : Finset V}
    (hS0 : S ≠ ∅) :
    Tendsto (fun r => absorptionTime (transitionMatrix G (qr r) r) S) atTop
        (𝓝 (absorptionTime (redMatrix G q) S)) ∧
      Tendsto (fun r => fixationTime (transitionMatrix G (qr r) r) S) atTop
        (𝓝 (absorptionTime (redMatrix G q) S)) := by
  have hred := redMatrix_isGood hG hq hspread
  have hgood : ∀ᶠ r in atTop, IsGood (transitionMatrix G (qr r) r) := by
    filter_upwards [eventually_gt_atTop 0, hk] with r hr hkr
    exact transitionMatrix_isGood hG hkr hr
  obtain ⟨-, hA, hT⟩ := tendsto_of_fsMatrix (tendsto_transitionMatrix_atTop_of_tendsto hk hlim)
    (fsMatrix_det_ne_zero hred) hgood S
  have hsolve : ∀ c, fsMatrix (redMatrix G q) *ᵥ ((fsMatrix (redMatrix G q))⁻¹ *ᵥ c) = c := by
    intro c
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (fsMatrix_det_ne_zero hred)), Matrix.one_mulVec]
  have hΦ : ∀ T, ((fsMatrix (redMatrix G q))⁻¹ *ᵥ rhsFix (redMatrix G q)) T =
      fixationProbFrom (redMatrix G q) T := fun T =>
    (fixationProbFrom_eq_of_fsMatrix hred (hsolve _) T).symm
  have hrhs : rhsCond ((fsMatrix (redMatrix G q))⁻¹ *ᵥ rhsFix (redMatrix G q)) = rhsAbs := by
    funext T
    simp only [rhsCond, rhsAbs]
    by_cases hT : T = ∅ ∨ T = univ
    · simp only [hT, ↓reduceIte]
    · simp only [hT, ↓reduceIte]
      rw [hΦ T, fixationProbFrom_redMatrix hG hq hspread (fun h => hT (Or.inl h))]
  have h1 : ((fsMatrix (redMatrix G q))⁻¹ *ᵥ rhsFix (redMatrix G q)) S = 1 := by
    rw [hΦ S, fixationProbFrom_redMatrix hG hq hspread hS0]
  have hτ : ((fsMatrix (redMatrix G q))⁻¹ *ᵥ rhsAbs) S = absorptionTime (redMatrix G q) S :=
    (absorptionTime_eq_of_fsMatrix hred (hsolve _) S).symm
  refine ⟨by rwa [hτ] at hA, ?_⟩
  have := hT (by rw [h1]; exact one_ne_zero)
  rwa [hrhs, h1, div_one, hτ] at this

-- The absorption time from a set other than `∅` and `V` is at least `1`.
theorem one_le_absorptionTime [Nonempty V] {P : Matrix (Finset V) (Finset V) ℝ} (hP : IsGood P)
    {S : Finset V} (hS0 : S ≠ ∅) (hSU : S ≠ univ) : 1 ≤ absorptionTime P S := by
  have hdet := fsMatrix_det_ne_zero hP
  have hsys : fsMatrix P *ᵥ ((fsMatrix P)⁻¹ *ᵥ rhsAbs) = rhsAbs := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  obtain ⟨hst, h0, hV, hreach⟩ := hP
  have hv0 : ((fsMatrix P)⁻¹ *ᵥ rhsAbs) ∅ = 0 := by
    simpa [rhsAbs] using ends_of_fsMatrix hsys (Or.inl rfl)
  have hvV : ((fsMatrix P)⁻¹ *ᵥ rhsAbs) univ = 0 := by
    simpa [rhsAbs] using ends_of_fsMatrix hsys (Or.inr rfl)
  have hsum := hasSum_absorptionTime hst h0 hV hreach hv0 hvV (fun T h1 h2 => by
    have hT : ¬(T = ∅ ∨ T = univ) := by tauto
    have := harmonic_of_fsMatrix hsys hT
    rw [hv0, hvV] at this
    simp only [rhsAbs, ite_eq_right_of_eq_false _ _ (eq_false hT)] at this
    linarith) S
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  have hnonneg : ∀ t : ℕ, 0 ≤ 1 - (P ^ t) S ∅ - (P ^ t) S univ := fun t => by
    have hpow := Submonoid.pow_mem (Matrix.rowStochastic ℝ (Finset V)) hst t
    have hrow := Matrix.sum_row_of_mem_rowStochastic hpow S
    have hnn := (Matrix.mem_rowStochastic.mp hpow).1
    have : (P ^ t) S ∅ + (P ^ t) S univ ≤ ∑ T, (P ^ t) S T := by
      rw [← sum_pair hne]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun T _ _ => hnn S T
    linarith [hrow]
  have h0t := le_hasSum hsum 0 fun t _ => hnonneg t
  simp only [pow_zero, Matrix.one_apply, hS0, hSU, ↓reduceIte, sub_zero] at h0t
  unfold absorptionTime
  rw [hsum.tsum_eq]
  exact h0t

/-- **Fixation becomes certain for a large mutant fitness.** Let `G` be a connected finite simple
graph, `S` a set of vertices other than `∅` and `V`, and `0 < p ≤ 1`. For each of the birth-death
Moran process on `G` with mutant fitness `r` (`BirthDeathMoran.transitionMatrix`, with fitness `r`
for every mutant and `1` for every resident), Bernoulli proliferation (`bernoulliMatrix G r p`) and
binomial proliferation (`binomialMatrix G r p`), as `r → ∞`, the fixation probability from `S`
(`BdDbMoran.fixationProbFrom`) tends to `1`, and the absorption time (`absorptionTime`) and the
fixation time (`fixationTime`) from `S` converge to the same limit.

Source's version: Alcalde Cuesta, Guerberoff and Lozano Rojo state, for any graph, any state
`S ≠ ∅, V` and any `p > 0`, that the fixation probabilities from `S` tend to `1` and that
`lim τ_S = lim T_S` as `r → ∞` (Proposition 2.1); the existence of the limits is derived here.

Source: F. Alcalde Cuesta, G. Guerberoff and Á. Lozano Rojo, "Absorption and fixation times for
evolutionary processes on graphs", R. Soc. Open Sci. 13 (2026) 260131, numbering of
arXiv:2601.09737v1 (the version read), Section 2, Proposition 2.1. -/
theorem tendsto_atTop_fixation_absorption (hG : G.Connected) {S : Finset V} (hS0 : S ≠ ∅)
    (hSU : S ≠ univ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (Tendsto (fun r => fixationProbFrom
        (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)) S)
        atTop (𝓝 1) ∧
      ∃ L, Tendsto (fun r => absorptionTime
          (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1))
          S) atTop (𝓝 L) ∧
        Tendsto (fun r => fixationTime
          (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1))
          S) atTop (𝓝 L)) ∧
    (Tendsto (fun r => fixationProbFrom (bernoulliMatrix G r p) S) atTop (𝓝 1) ∧
      ∃ L, Tendsto (fun r => absorptionTime (bernoulliMatrix G r p) S) atTop (𝓝 L) ∧
        Tendsto (fun r => fixationTime (bernoulliMatrix G r p) S) atTop (𝓝 L)) ∧
    (Tendsto (fun r => fixationProbFrom (binomialMatrix G r p) S) atTop (𝓝 1) ∧
      ∃ L, Tendsto (fun r => absorptionTime (binomialMatrix G r p) S) atTop (𝓝 L) ∧
        Tendsto (fun r => fixationTime (binomialMatrix G r p) S) atTop (𝓝 L)) := by
  obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hS0
  obtain ⟨w, hw⟩ : ∃ w, w ∉ S := by
    by_contra hc
    push Not at hc
    exact hSU (eq_univ_of_forall hc)
  have : Nonempty V := ⟨u⟩
  have huw : u ≠ w := fun h => hw (h ▸ hu)
  have : Nontrivial V := nontrivial_of_ne u w huw
  have hdeg : ∀ v, G.degree v ≠ 0 := fun v => (hG.preconnected.degree_pos_of_nontrivial v).ne'
  have hM : ∀ r, Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r)
      (fun _ => 1) = transitionMatrix G (moranKernel G) r := fun r =>
    (transitionMatrix_moranKernel hdeg r).symm
  refine ⟨?_, ?_, ?_⟩
  · simp only [hM]
    exact tendsto_atTop_of_kernel hG (moranKernel_isKernel hdeg) moranKernel_spreads hS0
  · exact tendsto_atTop_of_kernel hG (bernoulliKernel_isKernel hp0.le hp1)
      (bernoulliKernel_spreads hp0) hS0
  · exact tendsto_atTop_of_kernel hG (binomialKernel_isKernel hp0.le hp1)
      (binomialKernel_spreads hp0) hS0

end LargeFitness

/-! ### Monotonicity in the set of mutants -/

-- The expected value of `g` after the individual at `v` reproduces.
noncomputable def moveExp (q : V → Finset V → ℝ) (S : Finset V) (v : V) (g : Finset V → ℝ) : ℝ :=
  if v ∈ S then ∑ A ∈ (G.neighborFinset v).powerset, q v A * g (S ∪ A)
  else ∑ u, dispersal G v u * g (S.erase u)

-- The lazy chain with clock `K`: `L(S, T) = c_S P(S, T) + (1 - c_S) [S = T]`, `c_S = F_S / (N K)`.
private noncomputable def lazyMatrix (q : V → Finset V → ℝ) (r K : ℝ) :
    Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun S T => (∑ w, fitness r S w) / (Fintype.card V * K) * transitionMatrix G q r S T +
    (1 - (∑ w, fitness r S w) / (Fintype.card V * K)) * (if S = T then 1 else 0)

section Monotone

variable {G} {q : V → Finset V → ℝ} {r : ℝ}

-- The one-step average as a sum over the vertex that acts.
theorem sum_transitionMatrix_mul_eq_moveExp (S : Finset V) (g : Finset V → ℝ) :
    ∑ T, transitionMatrix G q r S T * g T =
      ∑ v, fitness r S v / (∑ w, fitness r S w) * moveExp G q S v g := by
  rw [sum_transitionMatrix_mul]
  rfl

private theorem sum_lazyMatrix_mul [Nonempty V] (hr : 0 < r) {K : ℝ} (hK : 0 < K) (S : Finset V)
    (g : Finset V → ℝ) :
    ∑ T, lazyMatrix G q r K S T * g T =
      ∑ v, (Fintype.card V : ℝ)⁻¹ * (fitness r S v / K * moveExp G q S v g +
        (1 - fitness r S v / K) * g S) := by
  have hF : 0 < ∑ w, fitness r S w := sum_pos (fun w _ => fitness_pos hr S w) univ_nonempty
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  simp only [lazyMatrix, Matrix.of_apply, add_mul, sum_add_distrib, mul_assoc, ← mul_sum,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [sum_transitionMatrix_mul_eq_moveExp, mul_sum]
  have h1 : ∀ v, (∑ w, fitness r S w) / (Fintype.card V * K) *
      (fitness r S v / (∑ w, fitness r S w) * moveExp G q S v g) =
      (Fintype.card V : ℝ)⁻¹ * (fitness r S v / K * moveExp G q S v g) := fun v => by
    field_simp
  rw [sum_congr rfl fun v _ => h1 v]
  have h2 : (1 - (∑ w, fitness r S w) / (Fintype.card V * K)) * g S =
      ∑ v, (Fintype.card V : ℝ)⁻¹ * ((1 - fitness r S v / K) * g S) := by
    rw [← mul_sum, ← sum_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
      ← sum_div]
    field_simp
  rw [h2, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun v _ => by ring

-- One step of the lazy chains from `S ⊆ S'` preserves the order of a monotone function.
private theorem lazy_step_mono [Nonempty V] (hq : IsKernel G q) (hr : 0 < r) {K : ℝ} (hK : 1 ≤ K)
    (hrK : r ≤ K) {g : Finset V → ℝ} (hg : ∀ T T', T ⊆ T' → g T ≤ g T') {S S' : Finset V}
    (hSS : S ⊆ S') :
    ∑ T, lazyMatrix G q r K S T * g T ≤ ∑ T, lazyMatrix G q r K S' T * g T := by
  have hK0 : 0 < K := by linarith
  rw [sum_lazyMatrix_mul hr hK0, sum_lazyMatrix_mul hr hK0]
  refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hmut : ∀ U, v ∈ U → g U ≤ moveExp G q U v g := fun U hv => by
    simp only [moveExp, hv, ↓reduceIte]
    calc g U = ∑ A ∈ (G.neighborFinset v).powerset, q v A * g U := by rw [← sum_mul, hq.2 v,
          one_mul]
      _ ≤ _ := sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hg _ _ subset_union_left)
          (hq.1 v A)
  have hres : ∀ U, v ∉ U → moveExp G q U v g ≤ g U := fun U hv => by
    simp only [moveExp, hv, ↓reduceIte]
    calc ∑ u, dispersal G v u * g (U.erase u) ≤ ∑ u, dispersal G v u * g U :=
          sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hg _ _ (erase_subset u U))
            (dispersal_nonneg (G := G) v u)
      _ = g U := by rw [← sum_mul, sum_dispersal (G := G), one_mul]
  have hr1 : r / K ≤ 1 := (div_le_one hK0).mpr hrK
  have h1K : 1 / K ≤ 1 := (div_le_one hK0).mpr hK
  by_cases hv : v ∈ S
  · have hv' : v ∈ S' := hSS hv
    simp only [fitness, hv, hv', ↓reduceIte]
    have hm : moveExp G q S v g ≤ moveExp G q S' v g := by
      simp only [moveExp, hv, hv', ↓reduceIte]
      exact sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hg _ _ (union_subset_union hSS
        (subset_refl A))) (hq.1 v A)
    have := hg _ _ hSS
    have h0 : 0 ≤ r / K := by positivity
    nlinarith
  · by_cases hv' : v ∈ S'
    · simp only [fitness, hv, hv', ↓reduceIte]
      have := hg _ _ hSS
      have h2 := hres S hv
      have h3 := hmut S' hv'
      have h0 : 0 ≤ r / K := by positivity
      have h0' : 0 ≤ 1 / K := by positivity
      nlinarith
    · simp only [fitness, hv, hv', ↓reduceIte]
      have hm : moveExp G q S v g ≤ moveExp G q S' v g := by
        simp only [moveExp, hv, hv', ↓reduceIte]
        exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hg _ _ (erase_subset_erase u hSS))
          (dispersal_nonneg (G := G) v u)
      have := hg _ _ hSS
      have h0' : 0 ≤ 1 / K := by positivity
      nlinarith

private theorem lazyMatrix_isGood [Nonempty V] (hG : G.Connected) (hq : IsKernel G q) (hr : 0 < r)
    {K : ℝ} (hK : 1 ≤ K) (hrK : r ≤ K) : IsGood (lazyMatrix G q r K) := by
  have hK0 : 0 < K := by linarith
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨hst, h0, hV, hreach⟩ := transitionMatrix_isGood hG hq hr (G := G)
  have hc : ∀ S : Finset V, 0 < (∑ w, fitness r S w) / (Fintype.card V * K) := fun S =>
    div_pos (sum_pos (fun w _ => fitness_pos hr S w) univ_nonempty) (by positivity)
  have hc1 : ∀ S : Finset V, (∑ w, fitness r S w) / (Fintype.card V * K) ≤ 1 := fun S => by
    rw [div_le_one (by positivity)]
    calc ∑ w, fitness r S w ≤ ∑ _w : V, K := sum_le_sum fun w _ => by
          simp only [fitness]; split_ifs <;> linarith
      _ = Fintype.card V * K := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hnn : ∀ S T, 0 ≤ lazyMatrix G q r K S T := fun S T => by
    simp only [lazyMatrix, Matrix.of_apply]
    exact add_nonneg (mul_nonneg (hc S).le (Matrix.nonneg_of_mem_rowStochastic hst))
      (mul_nonneg (by linarith [hc1 S]) (by split_ifs <;> norm_num))
  have hrow : ∀ S, ∑ T, lazyMatrix G q r K S T = 1 := fun S => by
    simp only [lazyMatrix, Matrix.of_apply, sum_add_distrib, ← mul_sum,
      Matrix.sum_row_of_mem_rowStochastic hst S, sum_ite_eq, mem_univ, ↓reduceIte]
    ring
  -- `L ≥ c P` entrywise, so `Lⁿ ≥ cⁿ Pⁿ`
  set c := Finset.univ.inf' (univ_nonempty (α := Finset V)) (fun S : Finset V =>
    (∑ w, fitness r S w) / (Fintype.card V * K)) with hcdef
  have hcpos : 0 < c := by
    rw [hcdef, Finset.lt_inf'_iff]
    exact fun S _ => hc S
  have hge : ∀ S T, c * transitionMatrix G q r S T ≤ lazyMatrix G q r K S T := fun S T => by
    simp only [lazyMatrix, Matrix.of_apply]
    have : c ≤ (∑ w, fitness r S w) / (Fintype.card V * K) :=
      Finset.inf'_le _ (mem_univ S)
    have h1 := Matrix.nonneg_of_mem_rowStochastic hst (i := S) (j := T)
    have h2 : 0 ≤ (1 - (∑ w, fitness r S w) / (Fintype.card V * K)) * (if S = T then 1 else 0) :=
      mul_nonneg (by linarith [hc1 S]) (by split_ifs <;> norm_num)
    nlinarith
  have hpow : ∀ n S T, c ^ n * (transitionMatrix G q r ^ n) S T ≤ (lazyMatrix G q r K ^ n) S T := by
    intro n
    induction n with
    | zero => intro S T; simp
    | succ n ih =>
      intro S T
      rw [pow_succ' (transitionMatrix G q r), pow_succ' (lazyMatrix G q r K), Matrix.mul_apply,
        Matrix.mul_apply, mul_sum]
      refine sum_le_sum fun U _ => ?_
      have h1 := hge S U
      have h2 := ih U T
      have h3 : 0 ≤ (transitionMatrix G q r ^ n) U T := by
        have := pow_mem hst n
        exact Matrix.nonneg_of_mem_rowStochastic this
      have h4 : 0 ≤ transitionMatrix G q r S U := Matrix.nonneg_of_mem_rowStochastic hst
      have h5 : 0 ≤ lazyMatrix G q r K S U := hnn S U
      calc c ^ (n + 1) * (transitionMatrix G q r S U * (transitionMatrix G q r ^ n) U T)
          = (c * transitionMatrix G q r S U) * (c ^ n * (transitionMatrix G q r ^ n) U T) := by
            ring
        _ ≤ lazyMatrix G q r K S U * (lazyMatrix G q r K ^ n) U T :=
            mul_le_mul h1 h2 (by positivity) h5
  refine ⟨Matrix.mem_rowStochastic_iff_sum.mpr ⟨hnn, hrow⟩, ?_, ?_, fun S hS0 hSU => ?_⟩
  · simp only [lazyMatrix, Matrix.of_apply, h0, ↓reduceIte]
    ring
  · simp only [lazyMatrix, Matrix.of_apply, hV, ↓reduceIte]
    ring
  · obtain ⟨n, b, hb, hpos⟩ := hreach S hS0 hSU
    exact ⟨n, b, hb, lt_of_lt_of_le (mul_pos (pow_pos hcpos n) hpos) (hpow n S b)⟩

-- The lazy chain has the same fixation probabilities.
private theorem fixationProbFrom_lazyMatrix [Nonempty V] (hG : G.Connected) (hq : IsKernel G q)
    (hr : 0 < r) {K : ℝ} (hK : 1 ≤ K) (hrK : r ≤ K) (S : Finset V) :
    fixationProbFrom (lazyMatrix G q r K) S = fixationProbFrom (transitionMatrix G q r) S := by
  obtain ⟨hst, h0, hV, hreach⟩ := lazyMatrix_isGood hG hq hr hK hrK (G := G)
  obtain ⟨hstP, h0P, hVP, hreachP⟩ := transitionMatrix_isGood hG hq hr (G := G)
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  have h2 : fixationProbFrom (lazyMatrix G q r K) S =
      limUnder atTop fun n => (lazyMatrix G q r K ^ n) S univ := rfl
  rw [h2]
  refine Matrix.limUnder_pow_apply_eq_of_harmonic hst (B := {T | T = ∅ ∨ T = univ})
    (fun b hb => by rcases hb with rfl | rfl; · exact h0
                    · exact hV) (fun T hT => ?_) (Or.inr rfl)
    (φ := fun T => fixationProbFrom (transitionMatrix G q r) T) (fun T hT => ?_)
    (Matrix.limUnder_pow_apply_self_of_absorbing hstP hVP)
    (fun b hb hbV => by rcases hb with rfl | rfl
                        · exact Matrix.limUnder_pow_apply_eq_zero_of_absorbing hstP h0P hne
                        · exact absurd rfl hbV) S
  · obtain ⟨n, b, hb, hpos⟩ := hreach T (fun h => hT (Or.inl h)) (fun h => hT (Or.inr h))
    exact ⟨n, b, by simpa using hb, hpos⟩
  · have hharm : fixationProbFrom (transitionMatrix G q r) T =
        ∑ y, transitionMatrix G q r T y * fixationProbFrom (transitionMatrix G q r) y :=
      Matrix.limUnder_pow_apply_eq_sum_of_absorbing hstP hVP T
    simp only [lazyMatrix, Matrix.of_apply, add_mul, sum_add_distrib, mul_assoc, ← mul_sum,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [← hharm]
    ring

-- The fixation probability is monotone in the set of mutants.
private theorem fixationProbFrom_mono [Nonempty V] (hG : G.Connected) (hq : IsKernel G q)
    (hr : 0 < r)
    {S S' : Finset V} (hSS : S ⊆ S') :
    fixationProbFrom (transitionMatrix G q r) S ≤ fixationProbFrom (transitionMatrix G q r) S' := by
  set K := max r 1 + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith [le_max_right r 1]
  have hrK : r ≤ K := by rw [hK]; linarith [le_max_left r 1]
  obtain ⟨hst, h0, hV, hreach⟩ := lazyMatrix_isGood hG hq hr hK1 hrK (G := G)
  rw [← fixationProbFrom_lazyMatrix hG hq hr hK1 hrK S,
    ← fixationProbFrom_lazyMatrix hG hq hr hK1 hrK S']
  -- the `n`-step fixation probabilities are monotone in the set
  have hmono : ∀ n T T', T ⊆ T' → (lazyMatrix G q r K ^ n) T univ ≤
      (lazyMatrix G q r K ^ n) T' univ := by
    intro n
    induction n with
    | zero =>
      intro T T' hTT
      simp only [pow_zero, Matrix.one_apply]
      by_cases hT : T = univ
      · subst hT
        rw [univ_subset_iff.mp hTT]
      · simp only [hT, ↓reduceIte]
        split_ifs <;> norm_num
    | succ n ih =>
      intro T T' hTT
      rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      exact lazy_step_mono hq hr hK1 hrK ih hTT
  exact le_of_tendsto_of_tendsto' (Matrix.tendsto_pow_apply_of_absorbing hst hV S)
    (Matrix.tendsto_pow_apply_of_absorbing hst hV S') fun n => hmono n S S' hSS

end Monotone

/-! ### Comparisons in the proliferation parameter -/

section Compare

variable {G} {q q' : V → Finset V → ℝ} {r : ℝ}

-- A function above its one-step averages, `0` at `∅` and `1` at `V`, lies above the fixation
-- probability.
private theorem fixationProbFrom_le_of_superharmonic [Nonempty V]
    {P : Matrix (Finset V) (Finset V) ℝ}
    (hP : IsGood P) {u : Finset V → ℝ} (hu0 : u ∅ = 0) (huV : u univ = 1)
    (hsup : ∀ S, S ≠ ∅ → S ≠ univ → ∑ T, P S T * u T ≤ u S) (S : Finset V) :
    fixationProbFrom P S ≤ u S := by
  obtain ⟨hst, h0, hV, hreach⟩ := hP
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  have key := Matrix.sum_limUnder_pow_apply_mul_le_of_superharmonic hst (B := {∅, univ})
    (fun b hb => by rcases mem_insert.mp hb with rfl | hb; · exact h0
                    · rw [mem_singleton.mp hb]; exact hV)
    (fun x hx => hreach x (fun h => hx (by simp [h])) (fun h => hx (by simp [h])))
    (fun x hx => hsup x (fun h => hx (by simp [h])) (fun h => hx (by simp [h]))) S
  rw [sum_pair hne, hu0, huV, mul_zero, zero_add, mul_one] at key
  exact key

-- A function below its one-step averages, `0` at `∅` and `1` at `V`, lies below the fixation
-- probability.
theorem le_fixationProbFrom_of_subharmonic [Nonempty V] {P : Matrix (Finset V) (Finset V) ℝ}
    (hP : IsGood P) {u : Finset V → ℝ} (hu0 : u ∅ = 0) (huV : u univ = 1)
    (hsub : ∀ S, S ≠ ∅ → S ≠ univ → u S ≤ ∑ T, P S T * u T) (S : Finset V) :
    u S ≤ fixationProbFrom P S := by
  obtain ⟨hst, h0, hV, hreach⟩ := hP
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  have key := Matrix.le_sum_limUnder_pow_apply_mul_of_subharmonic hst (B := {∅, univ})
    (fun b hb => by rcases mem_insert.mp hb with rfl | hb; · exact h0
                    · rw [mem_singleton.mp hb]; exact hV)
    (fun x hx => hreach x (fun h => hx (by simp [h])) (fun h => hx (by simp [h])))
    (fun x hx => hsub x (fun h => hx (by simp [h])) (fun h => hx (by simp [h]))) S
  rw [sum_pair hne, hu0, huV, mul_zero, zero_add, mul_one] at key
  exact key

omit [Fintype V] [DecidableEq V] in
-- The binomial distribution increases with `p` for monotone functions, with a margin.
private theorem binomial_sum_mono (N : Finset V) {h : Finset V → ℝ}
    (hh : ∀ A A', A ⊆ A' → h A ≤ h A')
    {p p' : ℝ} (hp' : 0 ≤ p') (hpp : p' ≤ p) (hp : p ≤ 1) :
    ∑ A ∈ N.powerset, p' ^ #A * (1 - p') ^ (#N - #A) * h A + (p - p') ^ #N * (h N - h ∅) ≤
      ∑ A ∈ N.powerset, p ^ #A * (1 - p) ^ (#N - #A) * h A := by
  classical
  induction N using Finset.induction_on generalizing h with
  | empty => simp
  | insert w N₀ hw ih =>
    set m := #N₀ with hm
    have hcard : #(insert w N₀) = m + 1 := card_insert_of_notMem hw
    -- split the sums over the sets with and without `w`
    have hsplit : ∀ x : ℝ, ∑ A ∈ (insert w N₀).powerset, x ^ #A * (1 - x) ^ (#(insert w N₀) - #A)
        * h A = (1 - x) * ∑ A ∈ N₀.powerset, x ^ #A * (1 - x) ^ (m - #A) * h A +
          x * ∑ A ∈ N₀.powerset, x ^ #A * (1 - x) ^ (m - #A) * h (insert w A) := by
      intro x
      rw [sum_powerset_insert hw, hcard, mul_sum, mul_sum]
      congr 1
      · refine sum_congr rfl fun A hA => ?_
        have hA' : #A ≤ m := card_le_card (mem_powerset.mp hA)
        rw [show m + 1 - #A = (m - #A) + 1 by omega, pow_succ]
        ring
      · refine sum_congr rfl fun A hA => ?_
        have hwA : w ∉ A := fun h => hw (mem_powerset.mp hA h)
        have hA' : #A ≤ m := card_le_card (mem_powerset.mp hA)
        rw [card_insert_of_notMem hwA, show m + 1 - (#A + 1) = m - #A by omega, pow_succ]
        ring
    rw [hsplit p, hsplit p', hcard]
    have hmono_plus : ∀ A A', A ⊆ A' → h (insert w A) ≤ h (insert w A') := fun A A' hAA =>
      hh _ _ (insert_subset_insert w hAA)
    have ih1 := ih hh
    have ih2 := ih hmono_plus
    -- the average of `h(· ∪ {w}) - h(·)` under `p'` is at least its term at `∅`
    have hdiff : (1 - p') ^ m * (h {w} - h ∅) ≤
        ∑ A ∈ N₀.powerset, p' ^ #A * (1 - p') ^ (m - #A) * (h (insert w A) - h A) := by
      have hterm : ∀ A ∈ N₀.powerset,
          0 ≤ p' ^ #A * (1 - p') ^ (m - #A) * (h (insert w A) - h A) :=
        fun A _ => mul_nonneg (mul_nonneg (pow_nonneg hp' _) (pow_nonneg (by linarith) _))
          (sub_nonneg.mpr (hh _ _ (subset_insert w A)))
      have := single_le_sum hterm (empty_mem_powerset N₀)
      simpa using this
    have hsplit2 : ∑ A ∈ N₀.powerset, p' ^ #A * (1 - p') ^ (m - #A) * (h (insert w A) - h A) =
        ∑ A ∈ N₀.powerset, p' ^ #A * (1 - p') ^ (m - #A) * h (insert w A) -
          ∑ A ∈ N₀.powerset, p' ^ #A * (1 - p') ^ (m - #A) * h A := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun A _ => by ring
    have hN : insert w N₀ = insert w N₀ := rfl
    have hwN : h (insert w ∅) = h {w} := rfl
    -- the three nonnegative parts
    have hq1 : 0 ≤ 1 - p := by linarith
    have hpm : 0 ≤ p - p' := by linarith
    have hA1 : h N₀ - h ∅ ≥ 0 := sub_nonneg.mpr (hh _ _ (empty_subset _))
    have hA2 : h (insert w N₀) - h {w} ≥ 0 := sub_nonneg.mpr (hh _ _
      (singleton_subset_iff.mpr (mem_insert_self w N₀)))
    have hA3 : h {w} - h ∅ ≥ 0 := sub_nonneg.mpr (hh _ _ (empty_subset _))
    have hpow1 : (p - p') ^ m * (p - p') ≤ (p - p') ^ m * p :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hpm m)
    have hpow2 : (p - p') ^ m ≤ (1 - p') ^ m := pow_le_pow_left₀ hpm (by linarith) m
    rw [insert_empty] at ih2
    have e1 : (p - p') ^ (m + 1) * (h (insert w N₀) - h ∅) =
        (p - p') ^ m * (p - p') * (h (insert w N₀) - h {w}) +
          (p - p') * ((p - p') ^ m * (h {w} - h ∅)) := by ring
    rw [e1]
    have t1 : (p - p') ^ m * (p - p') * (h (insert w N₀) - h {w}) ≤
        p * ((p - p') ^ m * (h (insert w N₀) - h {w})) := by nlinarith
    have t2 : (p - p') * ((p - p') ^ m * (h {w} - h ∅)) ≤
        (p - p') * ((1 - p') ^ m * (h {w} - h ∅)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow2 hA3) hpm
    have t3 : 0 ≤ (1 - p) * ((p - p') ^ m * (h N₀ - h ∅)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ih1 hq1, mul_le_mul_of_nonneg_left ih2
      (show (0 : ℝ) ≤ p by linarith), mul_le_mul_of_nonneg_left hdiff hpm]

-- The one-step averages under two kernels differ only through the moves of the mutants.
private theorem sum_transitionMatrix_mul_sub (S : Finset V) (g : Finset V → ℝ) :
    ∑ T, transitionMatrix G q' r S T * g T - ∑ T, transitionMatrix G q r S T * g T =
      ∑ v ∈ S, fitness r S v / (∑ w, fitness r S w) *
        (∑ A ∈ (G.neighborFinset v).powerset, q' v A * g (S ∪ A) -
          ∑ A ∈ (G.neighborFinset v).powerset, q v A * g (S ∪ A)) := by
  rw [sum_transitionMatrix_mul, sum_transitionMatrix_mul, ← sum_sub_distrib]
  rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
  have h2 : ∑ v ∈ univ.filter (fun v => v ∉ S), (fitness r S v / (∑ w, fitness r S w) *
      (if v ∈ S then ∑ A ∈ (G.neighborFinset v).powerset, q' v A * g (S ∪ A)
        else ∑ u, dispersal G v u * g (S.erase u)) - fitness r S v / (∑ w, fitness r S w) *
      (if v ∈ S then ∑ A ∈ (G.neighborFinset v).powerset, q v A * g (S ∪ A)
        else ∑ u, dispersal G v u * g (S.erase u))) = 0 :=
    sum_eq_zero fun v hv => by simp [(mem_filter.mp hv).2]
  rw [h2, add_zero, filter_mem_eq_inter, univ_inter]
  exact sum_congr rfl fun v hv => by simp only [hv, ↓reduceIte]; ring

-- If `q'` moves the fixation probabilities of `q'` more than `q`, the fixation probabilities under
-- `q` lie below those under `q'`.
private theorem fixationProbFrom_le_of_dom [Nonempty V] (hG : G.Connected) (hq : IsKernel G q)
    (hq' : IsKernel G q') (hr : 0 < r)
    (hdom : ∀ S, ∀ v ∈ S, ∑ A ∈ (G.neighborFinset v).powerset,
        q v A * fixationProbFrom (transitionMatrix G q' r) (S ∪ A) ≤
      ∑ A ∈ (G.neighborFinset v).powerset,
        q' v A * fixationProbFrom (transitionMatrix G q' r) (S ∪ A)) (S : Finset V) :
    fixationProbFrom (transitionMatrix G q r) S ≤ fixationProbFrom (transitionMatrix G q' r) S := by
  obtain ⟨hst', h0', hV', -⟩ := transitionMatrix_isGood hG hq' hr (G := G)
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  refine fixationProbFrom_le_of_superharmonic (transitionMatrix_isGood hG hq hr)
    (Matrix.limUnder_pow_apply_eq_zero_of_absorbing hst' h0' hne)
    (Matrix.limUnder_pow_apply_self_of_absorbing hst' hV') (fun T _ _ => ?_) S
  have hharm : fixationProbFrom (transitionMatrix G q' r) T = ∑ U, transitionMatrix G q' r T U *
      fixationProbFrom (transitionMatrix G q' r) U :=
    Matrix.limUnder_pow_apply_eq_sum_of_absorbing hst' hV' T
  have hδ := sum_transitionMatrix_mul_sub (G := G) (q := q) (q' := q') (r := r) T
    (fun U => fixationProbFrom (transitionMatrix G q' r) U)
  have h0 : 0 ≤ ∑ v ∈ T, fitness r T v / (∑ w, fitness r T w) *
      (∑ A ∈ (G.neighborFinset v).powerset,
          q' v A * fixationProbFrom (transitionMatrix G q' r) (T ∪ A) -
        ∑ A ∈ (G.neighborFinset v).powerset,
          q v A * fixationProbFrom (transitionMatrix G q' r) (T ∪ A)) :=
    sum_nonneg fun v hv => mul_nonneg (div_nonneg (fitness_pos hr T v).le
      (sum_nonneg fun w _ => (fitness_pos hr T w).le)) (sub_nonneg.mpr (hdom T v hv))
  linarith

-- If `q'` moves every monotone function more than `q`, the fixation probabilities under `q` lie
-- below those under `q'`, with a margin `δ(S)` at every set.
private theorem fixationProbFrom_le_add [Nonempty V] (hG : G.Connected) (hq : IsKernel G q)
    (hq' : IsKernel G q') (hr : 0 < r)
    (hdom : ∀ S, ∀ v ∈ S, ∑ A ∈ (G.neighborFinset v).powerset,
        q v A * fixationProbFrom (transitionMatrix G q' r) (S ∪ A) ≤
      ∑ A ∈ (G.neighborFinset v).powerset,
        q' v A * fixationProbFrom (transitionMatrix G q' r) (S ∪ A)) (S : Finset V) :
    fixationProbFrom (transitionMatrix G q r) S +
        (∑ T, transitionMatrix G q' r S T * fixationProbFrom (transitionMatrix G q' r) T -
          ∑ T, transitionMatrix G q r S T * fixationProbFrom (transitionMatrix G q' r) T) *
          (if S = ∅ ∨ S = univ then 0 else 1) ≤
      fixationProbFrom (transitionMatrix G q' r) S := by
  set P := transitionMatrix G q r
  set P' := transitionMatrix G q' r
  set u := fun T => fixationProbFrom P' T
  obtain ⟨hst, h0, hV, hreach⟩ := transitionMatrix_isGood hG hq hr (G := G)
  obtain ⟨hst', h0', hV', hreach'⟩ := transitionMatrix_isGood hG hq' hr (G := G)
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  have hu0 : u ∅ = 0 := Matrix.limUnder_pow_apply_eq_zero_of_absorbing hst' h0' hne
  have huV : u univ = 1 := Matrix.limUnder_pow_apply_self_of_absorbing hst' hV'
  have hharm : ∀ T, u T = ∑ U, P' T U * u U := fun T =>
    Matrix.limUnder_pow_apply_eq_sum_of_absorbing hst' hV' T
  -- the margin is nonnegative
  have hδ : ∀ T, 0 ≤ ∑ U, P' T U * u U - ∑ U, P T U * u U := fun T => by
    rw [sum_transitionMatrix_mul_sub]
    exact sum_nonneg fun v hv => mul_nonneg (div_nonneg (fitness_pos hr T v).le
      (sum_nonneg fun w _ => (fitness_pos hr T w).le)) (sub_nonneg.mpr (hdom T v hv))
  -- `u` is superharmonic for `P`, so `Φ_P ≤ u`
  have hle : ∀ T, fixationProbFrom P T ≤ u T := fixationProbFrom_le_of_superharmonic
    (transitionMatrix_isGood hG hq hr) hu0 huV fun T _ _ => by
      have := hδ T
      rw [← hharm T] at this
      linarith
  by_cases hS : S = ∅ ∨ S = univ
  · simp only [hS, ↓reduceIte, mul_zero, add_zero]
    exact hle S
  · simp only [hS, ↓reduceIte, mul_one]
    -- `u - Φ_P` solves the first-step equations of `P` with the source term `δ`
    have hΦ : fixationProbFrom P S = ∑ T, P S T * fixationProbFrom P T :=
      Matrix.limUnder_pow_apply_eq_sum_of_absorbing hst hV S
    have hw : 0 ≤ ∑ T, P S T * (u T - fixationProbFrom P T) := sum_nonneg fun T _ =>
      mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hst) (sub_nonneg.mpr (hle T))
    have hsplit : ∑ T, P S T * (u T - fixationProbFrom P T) =
        ∑ T, P S T * u T - ∑ T, P S T * fixationProbFrom P T := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun T _ => by ring
    rw [← hharm S] at *
    linarith

-- A spreading process fixes with positive probability from every nonempty set.
private theorem fixationProbFrom_pos [Nonempty V] (hG : G.Connected) (hq : IsKernel G q)
    (hr : 0 < r)
    (hspread : Spreads G q) {T : Finset V} (hT : T ≠ ∅) :
    0 < fixationProbFrom (transitionMatrix G q r) T := by
  obtain ⟨n, hn⟩ := exists_pow_pos_univ hG hq hr hspread T hT
  obtain ⟨hst, -, hV, -⟩ := transitionMatrix_isGood hG hq hr (G := G)
  exact lt_of_lt_of_le hn ((Matrix.monotone_pow_apply_of_absorbing hst hV T).ge_of_tendsto
    (Matrix.tendsto_pow_apply_of_absorbing hst hV T) n)

-- The first-step equation at a single mutant: `(a + κ) Φ({v}) = a E_v`, where `a` is the
-- selection weight of the mutant, `κ` the total weight with which the residents replace it, and
-- `E_v` the average of `Φ` after the mutant reproduces.
theorem singleton_identity [Nonempty V] (hG : G.Connected) (hq : IsKernel G q) (hr : 0 < r)
    {v : V} :
    (fitness r {v} v / (∑ x, fitness r {v} x) +
        ∑ w ∈ univ.erase v, fitness r {v} w / (∑ x, fitness r {v} x) * dispersal G w v) *
      fixationProbFrom (transitionMatrix G q r) {v} =
    fitness r {v} v / (∑ x, fitness r {v} x) *
      moveExp G q {v} v (fun T => fixationProbFrom (transitionMatrix G q r) T) := by
  set P := transitionMatrix G q r
  set Φ := fun T => fixationProbFrom P T
  obtain ⟨hst, h0, hV, -⟩ := transitionMatrix_isGood hG hq hr (G := G)
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  have hΦ0 : Φ ∅ = 0 := Matrix.limUnder_pow_apply_eq_zero_of_absorbing hst h0 hne
  have hharm : Φ {v} = ∑ T, P {v} T * Φ T := Matrix.limUnder_pow_apply_eq_sum_of_absorbing hst hV _
  rw [sum_transitionMatrix_mul_eq_moveExp] at hharm
  have hF : 0 < ∑ w, fitness r {v} w := sum_pos (fun w _ => fitness_pos hr _ w) univ_nonempty
  have hres : ∀ w ∈ univ.erase v, moveExp G q {v} w Φ = (1 - dispersal G w v) * Φ {v} := by
    intro w hw
    have hwv : w ∉ ({v} : Finset V) := by simpa using ne_of_mem_erase hw
    simp only [moveExp, hwv, ↓reduceIte]
    rw [← add_sum_erase univ _ (mem_univ v), erase_singleton, hΦ0, mul_zero, zero_add]
    have : ∀ u ∈ univ.erase v, dispersal G w u * Φ (({v} : Finset V).erase u) =
        dispersal G w u * Φ {v} := fun u hu => by
      rw [erase_eq_of_notMem (by simpa [eq_comm] using ne_of_mem_erase hu)]
    rw [sum_congr rfl this, ← sum_mul]
    congr 1
    have h1 := sum_dispersal (G := G) w
    rw [← add_sum_erase univ _ (mem_univ v)] at h1
    linarith
  rw [← add_sum_erase univ (fun w => fitness r {v} w / (∑ x, fitness r {v} x) *
    moveExp G q {v} w Φ) (mem_univ v)] at hharm
  have hres_sum : ∑ w ∈ univ.erase v, fitness r {v} w / (∑ x, fitness r {v} x) *
      moveExp G q {v} w Φ = ∑ w ∈ univ.erase v, fitness r {v} w / (∑ x, fitness r {v} x) *
        ((1 - dispersal G w v) * Φ {v}) := sum_congr rfl fun w hw => by rw [hres w hw]
  rw [hres_sum] at hharm
  have hsum : fitness r {v} v / (∑ x, fitness r {v} x) +
      ∑ w ∈ univ.erase v, fitness r {v} w / (∑ x, fitness r {v} x) = 1 := by
    rw [add_sum_erase univ (fun w => fitness r {v} w / (∑ x, fitness r {v} x)) (mem_univ v),
      ← sum_div, div_self hF.ne']
  have hexp : ∑ w ∈ univ.erase v, fitness r {v} w / (∑ x, fitness r {v} x) *
      ((1 - dispersal G w v) * Φ {v}) =
      (∑ w ∈ univ.erase v, fitness r {v} w / (∑ x, fitness r {v} x)) * Φ {v} -
        (∑ w ∈ univ.erase v, fitness r {v} w / (∑ x, fitness r {v} x) * dispersal G w v) *
          Φ {v} := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by ring
  rw [hexp] at hharm
  linear_combination hharm + Φ {v} * hsum

-- A single mutant fixes with smaller probability than its closed neighbourhood.
private theorem fixationProbFrom_singleton_lt [Nonempty V] (hG : G.Connected) (hq : IsKernel G q)
    (hr : 0 < r) (hspread : Spreads G q) {v : V} (hv : ({v} : Finset V) ≠ univ) :
    fixationProbFrom (transitionMatrix G q r) {v} <
      fixationProbFrom (transitionMatrix G q r) (insert v (G.neighborFinset v)) := by
  set P := transitionMatrix G q r
  set Φ := fun T => fixationProbFrom P T
  obtain ⟨hst, h0, hV, -⟩ := transitionMatrix_isGood hG hq hr (G := G)
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  have hΦ0 : Φ ∅ = 0 := Matrix.limUnder_pow_apply_eq_zero_of_absorbing hst h0 hne
  have hharm : Φ {v} = ∑ T, P {v} T * Φ T := Matrix.limUnder_pow_apply_eq_sum_of_absorbing hst hV _
  rw [sum_transitionMatrix_mul_eq_moveExp] at hharm
  set N := insert v (G.neighborFinset v)
  have hF : 0 < ∑ w, fitness r {v} w := sum_pos (fun w _ => fitness_pos hr _ w) univ_nonempty
  -- the mutant's move
  have hmut : moveExp G q {v} v Φ ≤ Φ N := by
    simp only [moveExp, mem_singleton_self, ↓reduceIte]
    calc ∑ A ∈ (G.neighborFinset v).powerset, q v A * Φ ({v} ∪ A)
        ≤ ∑ A ∈ (G.neighborFinset v).powerset, q v A * Φ N := sum_le_sum fun A hA =>
          mul_le_mul_of_nonneg_left (fixationProbFrom_mono hG hq hr (by
            rw [singleton_union]
            exact insert_subset_insert v (mem_powerset.mp hA))) (hq.1 v A)
      _ = Φ N := by rw [← sum_mul, hq.2 v, one_mul]
  -- the moves of the residents
  have hres : ∀ w ∈ univ.erase v, moveExp G q {v} w Φ = (1 - dispersal G w v) * Φ {v} := by
    intro w hw
    have hwv : w ∉ ({v} : Finset V) := by simpa using ne_of_mem_erase hw
    simp only [moveExp, hwv, ↓reduceIte]
    rw [← add_sum_erase univ _ (mem_univ v), erase_singleton, hΦ0, mul_zero, zero_add]
    have : ∀ u ∈ univ.erase v, dispersal G w u * Φ (({v} : Finset V).erase u) =
        dispersal G w u * Φ {v} := fun u hu => by
      rw [erase_eq_of_notMem (by simpa [eq_comm] using ne_of_mem_erase hu)]
    rw [sum_congr rfl this, ← sum_mul]
    congr 1
    have h1 := sum_dispersal (G := G) w
    rw [← add_sum_erase univ _ (mem_univ v)] at h1
    linarith
  -- a neighbour of `v` can replace it
  obtain ⟨w₀, hw₀⟩ : ∃ w, w ≠ v := by
    by_contra hc
    push Not at hc
    exact hv (eq_univ_of_forall fun w => by simp [hc w])
  have : Nontrivial V := nontrivial_of_ne w₀ v hw₀
  have hdeg : G.degree v ≠ 0 := (hG.preconnected.degree_pos_of_nontrivial v).ne'
  obtain ⟨z, hz⟩ := (G.degree_pos_iff_exists_adj v).mp (Nat.pos_of_ne_zero hdeg)
  have hκ : 0 < ∑ w ∈ univ.erase v, fitness r {v} w / (∑ x, fitness r {v} x) * dispersal G w v := by
    have hterm : ∀ w ∈ univ.erase v, 0 ≤ fitness r {v} w / (∑ x, fitness r {v} x) *
        dispersal G w v := fun w _ => mul_nonneg (div_nonneg (fitness_pos hr _ w).le hF.le)
          (dispersal_nonneg (G := G) w v)
    refine lt_of_lt_of_le ?_ (single_le_sum hterm (mem_erase.mpr ⟨G.ne_of_adj hz |>.symm,
      mem_univ z⟩))
    exact mul_pos (div_pos (fitness_pos hr _ z) hF) (dispersal_pos_of_adj (G := G) hz.symm)
  have hNpos : 0 < Φ N := fixationProbFrom_pos hG hq hr hspread (insert_ne_empty v _)
  -- combine
  rw [← add_sum_erase univ (fun w => fitness r {v} w / (∑ x, fitness r {v} x) *
    moveExp G q {v} w Φ) (mem_univ v)] at hharm
  have hres_sum : ∑ w ∈ univ.erase v, fitness r {v} w / (∑ x, fitness r {v} x) *
      moveExp G q {v} w Φ = ∑ w ∈ univ.erase v, fitness r {v} w / (∑ x, fitness r {v} x) *
        ((1 - dispersal G w v) * Φ {v}) := sum_congr rfl fun w hw => by rw [hres w hw]
  rw [hres_sum] at hharm
  have hsum : fitness r {v} v / (∑ x, fitness r {v} x) +
      ∑ w ∈ univ.erase v, fitness r {v} w / (∑ x, fitness r {v} x) = 1 := by
    rw [add_sum_erase univ (fun w => fitness r {v} w / (∑ x, fitness r {v} x)) (mem_univ v),
      ← sum_div, div_self hF.ne']
  set a := fitness r {v} v / (∑ x, fitness r {v} x)
  set κ := ∑ w ∈ univ.erase v, fitness r {v} w / (∑ x, fitness r {v} x) * dispersal G w v
  have hexp : ∑ w ∈ univ.erase v, fitness r {v} w / (∑ x, fitness r {v} x) *
      ((1 - dispersal G w v) * Φ {v}) =
      (∑ w ∈ univ.erase v, fitness r {v} w / (∑ x, fitness r {v} x)) * Φ {v} - κ * Φ {v} := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by ring
  rw [hexp] at hharm
  have ha : 0 < a := div_pos (fitness_pos hr _ v) hF
  have hkey : (a + κ) * Φ {v} = a * moveExp G q {v} v Φ := by
    linear_combination hharm + Φ {v} * hsum
  have h1 : (a + κ) * Φ {v} ≤ a * Φ N := by
    rw [hkey]
    exact mul_le_mul_of_nonneg_left hmut ha.le
  have h2 : a * Φ N < (a + κ) * Φ N := by nlinarith
  have h3 : (a + κ) * Φ {v} < (a + κ) * Φ N := lt_of_le_of_lt h1 h2
  exact lt_of_mul_lt_mul_left h3 (by linarith)

end Compare

/-! ### Monotonicity in the proliferation parameter -/

section MonoP

variable {G} {r : ℝ}

-- The average of a function under the Bernoulli kernel.
theorem sum_bernoulliKernel_mul (p : ℝ) (v : V) (h : Finset V → ℝ) :
    ∑ A ∈ (G.neighborFinset v).powerset, bernoulliKernel G p v A * h A =
      p * h (G.neighborFinset v) + (1 - p) * h ∅ := by
  simp only [bernoulliKernel, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
    mem_powerset, subset_refl, ↓reduceIte, empty_subset]

-- Two kernels that agree on the sets of neighbours give the same process.
theorem transitionMatrix_congr {q q' : V → Finset V → ℝ}
    (h : ∀ v, ∀ A ⊆ G.neighborFinset v, q v A = q' v A) :
    transitionMatrix G q r = transitionMatrix G q' r := by
  ext S T
  simp only [transitionMatrix, Matrix.of_apply]
  refine sum_congr rfl fun v _ => ?_
  split_ifs
  · congr 1
    exact sum_congr rfl fun A hA => by rw [h v A (mem_powerset.mp hA)]
  · rfl

-- With `p = 1` the binomial and Bernoulli processes coincide, and with `p = 0` too.
theorem binomialMatrix_one : binomialMatrix G r 1 = bernoulliMatrix G r 1 := by
  refine transitionMatrix_congr fun v A hA => ?_
  by_cases hAN : A = G.neighborFinset v
  · subst hAN
    simp only [binomialKernel, bernoulliKernel, one_pow, one_mul, sub_self, Nat.sub_self,
      pow_zero, ↓reduceIte, add_zero, ite_self]
  · have hlt : #A < #(G.neighborFinset v) :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA, hAN⟩)
    have hA0 : #(G.neighborFinset v) - #A ≠ 0 := by omega
    simp only [binomialKernel, bernoulliKernel, one_pow, one_mul, sub_self, zero_pow hA0, hAN,
      ↓reduceIte, zero_add, ite_self]

-- With `p = 0` the two processes coincide too.
theorem binomialMatrix_zero : binomialMatrix G r 0 = bernoulliMatrix G r 0 := by
  refine transitionMatrix_congr fun v A hA => ?_
  by_cases hA0 : A = ∅
  · subst hA0
    simp only [binomialKernel, bernoulliKernel, card_empty, pow_zero, sub_zero, one_pow, mul_one,
      ↓reduceIte]
    split_ifs <;> ring
  · have h0 : #A ≠ 0 := by simpa using hA0
    simp only [binomialKernel, bernoulliKernel, zero_pow h0, zero_mul, hA0, ↓reduceIte, add_zero,
      ite_self]

omit [DecidableEq V] in
-- A kernel moves a monotone function less than the whole neighbourhood does.
private theorem sum_kernel_mul_le {q : V → Finset V → ℝ} (hq : IsKernel G q) (v : V)
    {h : Finset V → ℝ} (hh : ∀ A A', A ⊆ A' → h A ≤ h A') :
    ∑ A ∈ (G.neighborFinset v).powerset, q v A * h A ≤ h (G.neighborFinset v) := by
  calc ∑ A ∈ (G.neighborFinset v).powerset, q v A * h A
      ≤ ∑ A ∈ (G.neighborFinset v).powerset, q v A * h (G.neighborFinset v) :=
        sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (hh _ _ (mem_powerset.mp hA)) (hq.1 v A)
    _ = h (G.neighborFinset v) := by rw [← sum_mul, hq.2 v, one_mul]

-- Bernoulli proliferation with `p = 1` fixes at least as often as any process with the same
-- resident moves.
private theorem fixationProbFrom_le_bernoulli_one [Nonempty V] (hG : G.Connected) (hr : 0 < r)
    {q : V → Finset V → ℝ} (hq : IsKernel G q) (S : Finset V) :
    fixationProbFrom (transitionMatrix G q r) S ≤ fixationProbFrom (bernoulliMatrix G r 1) S := by
  refine fixationProbFrom_le_of_dom hG hq (bernoulliKernel_isKernel zero_le_one le_rfl) hr
    (fun T v _ => ?_) S
  rw [sum_bernoulliKernel_mul, sub_self, zero_mul, add_zero, one_mul]
  exact sum_kernel_mul_le hq v fun A A' hAA => fixationProbFrom_mono hG
    (bernoulliKernel_isKernel zero_le_one le_rfl) hr (union_subset_union (subset_refl T) hAA)

-- Bernoulli proliferation: a single mutant fixes strictly more often for a larger `p`.
theorem fixationProbFrom_bernoulli_lt [Nonempty V] (hG : G.Connected) (hr : 0 < r) {v : V}
    (hv : ({v} : Finset V) ≠ univ) {p p' : ℝ} (hp' : 0 ≤ p') (hpp : p' < p) (hp : p ≤ 1) :
    fixationProbFrom (bernoulliMatrix G r p') {v} <
      fixationProbFrom (bernoulliMatrix G r p) {v} := by
  unfold bernoulliMatrix
  have hk' := bernoulliKernel_isKernel (G := G) hp' (by linarith)
  have hk := bernoulliKernel_isKernel (G := G) (by linarith) hp
  have hmono : ∀ T T', T ⊆ T' → fixationProbFrom (transitionMatrix G (bernoulliKernel G p) r) T ≤
      fixationProbFrom (transitionMatrix G (bernoulliKernel G p) r) T' := fun T T' h =>
    fixationProbFrom_mono hG hk hr h
  have key := fixationProbFrom_le_add hG hk' hk hr (fun T w _ => by
    rw [sum_bernoulliKernel_mul, sum_bernoulliKernel_mul]
    have h1 := hmono _ _ (union_subset_union (subset_refl T) (empty_subset (G.neighborFinset w)))
    nlinarith [mul_nonneg (sub_nonneg.mpr hpp.le) (sub_nonneg.mpr h1)]) {v}
  have hS : ¬(({v} : Finset V) = ∅ ∨ ({v} : Finset V) = univ) := by
    rintro (h | h)
    · exact singleton_ne_empty v h
    · exact hv h
  simp only [hS, ↓reduceIte, mul_one] at key
  rw [sum_transitionMatrix_mul_sub, sum_singleton, sum_bernoulliKernel_mul,
    sum_bernoulliKernel_mul, union_empty, singleton_union] at key
  have hlt := fixationProbFrom_singleton_lt hG hk hr (bernoulliKernel_spreads (by linarith)) hv
  have hF : 0 < fitness r {v} v / ∑ w, fitness r {v} w :=
    div_pos (fitness_pos hr _ v) (sum_pos (fun w _ => fitness_pos hr _ w) univ_nonempty)
  have : 0 < (fitness r {v} v / ∑ w, fitness r {v} w) *
      (p * fixationProbFrom (transitionMatrix G (bernoulliKernel G p) r)
          (insert v (G.neighborFinset v)) +
        (1 - p) * fixationProbFrom (transitionMatrix G (bernoulliKernel G p) r) {v} -
        (p' * fixationProbFrom (transitionMatrix G (bernoulliKernel G p) r)
          (insert v (G.neighborFinset v)) +
          (1 - p') * fixationProbFrom (transitionMatrix G (bernoulliKernel G p) r) {v})) := by
    apply mul_pos hF
    nlinarith
  linarith

-- Binomial proliferation: a single mutant fixes strictly more often for a larger `p`.
private theorem fixationProbFrom_binomial_lt [Nonempty V] (hG : G.Connected) (hr : 0 < r) {v : V}
    (hv : ({v} : Finset V) ≠ univ) {p p' : ℝ} (hp' : 0 ≤ p') (hpp : p' < p) (hp : p ≤ 1) :
    fixationProbFrom (binomialMatrix G r p') {v} <
      fixationProbFrom (binomialMatrix G r p) {v} := by
  unfold binomialMatrix
  have hk' := binomialKernel_isKernel (G := G) hp' (by linarith)
  have hk := binomialKernel_isKernel (G := G) (by linarith) hp
  have hmono : ∀ T T', T ⊆ T' → fixationProbFrom (transitionMatrix G (binomialKernel G p) r) T ≤
      fixationProbFrom (transitionMatrix G (binomialKernel G p) r) T' := fun T T' h =>
    fixationProbFrom_mono hG hk hr h
  have hbin : ∀ T w, ∑ A ∈ (G.neighborFinset w).powerset, binomialKernel G p' w A *
        fixationProbFrom (transitionMatrix G (binomialKernel G p) r) (T ∪ A) +
      (p - p') ^ #(G.neighborFinset w) *
        (fixationProbFrom (transitionMatrix G (binomialKernel G p) r) (T ∪ G.neighborFinset w) -
          fixationProbFrom (transitionMatrix G (binomialKernel G p) r) (T ∪ ∅)) ≤
      ∑ A ∈ (G.neighborFinset w).powerset, binomialKernel G p w A *
        fixationProbFrom (transitionMatrix G (binomialKernel G p) r) (T ∪ A) := fun T w =>
    binomial_sum_mono (G.neighborFinset w)
      (h := fun A => fixationProbFrom (transitionMatrix G (binomialKernel G p) r) (T ∪ A))
      (fun A A' hAA => hmono _ _ (union_subset_union (subset_refl T) hAA)) hp' hpp.le hp
  have key := fixationProbFrom_le_add hG hk' hk hr (fun T w _ => by
    have h1 := hbin T w
    have h2 : 0 ≤ (p - p') ^ #(G.neighborFinset w) *
        (fixationProbFrom (transitionMatrix G (binomialKernel G p) r) (T ∪ G.neighborFinset w) -
          fixationProbFrom (transitionMatrix G (binomialKernel G p) r) (T ∪ ∅)) :=
      mul_nonneg (pow_nonneg (by linarith) _) (sub_nonneg.mpr (hmono _ _
        (union_subset_union (subset_refl T) (empty_subset _))))
    linarith) {v}
  have hS : ¬(({v} : Finset V) = ∅ ∨ ({v} : Finset V) = univ) := by
    rintro (h | h)
    · exact singleton_ne_empty v h
    · exact hv h
  simp only [hS, ↓reduceIte, mul_one] at key
  rw [sum_transitionMatrix_mul_sub, sum_singleton] at key
  have hlt := fixationProbFrom_singleton_lt hG hk hr (binomialKernel_spreads (by linarith)) hv
  have hF : 0 < fitness r {v} v / ∑ w, fitness r {v} w :=
    div_pos (fitness_pos hr _ v) (sum_pos (fun w _ => fitness_pos hr _ w) univ_nonempty)
  have h1 := hbin {v} v
  rw [union_empty, singleton_union] at h1
  have hpos : 0 < (p - p') ^ #(G.neighborFinset v) *
      (fixationProbFrom (transitionMatrix G (binomialKernel G p) r)
          (insert v (G.neighborFinset v)) -
        fixationProbFrom (transitionMatrix G (binomialKernel G p) r) {v}) :=
    mul_pos (pow_pos (by linarith) _) (sub_pos.mpr hlt)
  have : 0 < (fitness r {v} v / ∑ w, fitness r {v} w) *
      (∑ A ∈ (G.neighborFinset v).powerset, binomialKernel G p v A *
          fixationProbFrom (transitionMatrix G (binomialKernel G p) r) ({v} ∪ A) -
        ∑ A ∈ (G.neighborFinset v).powerset, binomialKernel G p' v A *
          fixationProbFrom (transitionMatrix G (binomialKernel G p) r) ({v} ∪ A)) := by
    apply mul_pos hF
    linarith
  linarith

end MonoP

/-! ### Critical proliferation -/

section Critical

variable {G} {r : ℝ}

-- The entries of the process are continuous in a parameter of the kernel.
private theorem continuous_transitionMatrix_apply {q : ℝ → V → Finset V → ℝ}
    (hcont : ∀ v A, Continuous fun p => q p v A) (S T : Finset V) :
    Continuous fun p => transitionMatrix G (q p) r S T := by
  simp only [transitionMatrix, Matrix.of_apply]
  refine continuous_finsetSum _ fun v _ => continuous_const.mul ?_
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceIte]
    exact continuous_finsetSum _ fun A _ => (hcont v A).mul continuous_const
  · simp only [hv, ↓reduceIte]
    exact continuous_const

-- The fixation probabilities are continuous in a parameter of the kernel on `[0, 1]`.
private theorem continuousWithinAt_fixationProbFrom [Nonempty V] (hG : G.Connected) (hr : 0 < r)
    {q : ℝ → V → Finset V → ℝ} (hq : ∀ p ∈ Set.Icc (0 : ℝ) 1, IsKernel G (q p))
    (hcont : ∀ v A, Continuous fun p => q p v A) {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset V) :
    ContinuousWithinAt (fun p => fixationProbFrom (transitionMatrix G (q p) r) S)
      (Set.Icc 0 1) p₀ := by
  have hgood₀ := transitionMatrix_isGood hG (hq p₀ hp₀) hr (G := G)
  have hgood : ∀ᶠ p in 𝓝[Set.Icc 0 1] p₀, IsGood (transitionMatrix G (q p) r) :=
    eventually_nhdsWithin_of_forall fun p hp => transitionMatrix_isGood hG (hq p hp) hr
  obtain ⟨hF, -, -⟩ := tendsto_of_fsMatrix (l := 𝓝[Set.Icc 0 1] p₀)
    (Q := fun p => transitionMatrix G (q p) r) (P₀ := transitionMatrix G (q p₀) r)
    (fun S T => ((continuous_transitionMatrix_apply hcont S T).tendsto p₀).mono_left
      nhdsWithin_le_nhds) (fsMatrix_det_ne_zero hgood₀) hgood S
  have hsolve : fsMatrix (transitionMatrix G (q p₀) r) *ᵥ
      ((fsMatrix (transitionMatrix G (q p₀) r))⁻¹ *ᵥ rhsFix (transitionMatrix G (q p₀) r)) =
      rhsFix (transitionMatrix G (q p₀) r) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (fsMatrix_det_ne_zero hgood₀)), Matrix.one_mulVec]
  rw [← fixationProbFrom_eq_of_fsMatrix hgood₀ hsolve S] at hF
  exact hF

private theorem continuousOn_meanFixationProb [Nonempty V] (hG : G.Connected) (hr : 0 < r)
    {q : ℝ → V → Finset V → ℝ} (hq : ∀ p ∈ Set.Icc (0 : ℝ) 1, IsKernel G (q p))
    (hcont : ∀ v A, Continuous fun p => q p v A) :
    ContinuousOn (fun p => meanFixationProb (transitionMatrix G (q p) r)) (Set.Icc 0 1) := by
  intro p₀ hp₀
  unfold meanFixationProb
  refine ContinuousWithinAt.div_const ?_ _
  have := tendsto_finsetSum (univ : Finset V) fun v _ =>
    continuousWithinAt_fixationProbFrom hG hr hq hcont hp₀ {v}
  exact this

-- With `p = 0` a mutant never reproduces, so it never fixes.
theorem fixationProbFrom_bernoulli_zero [Nonempty V] (hG : G.Connected) (hr : 0 < r)
    {T : Finset V} (hT : T ≠ univ) : fixationProbFrom (bernoulliMatrix G r 0) T = 0 := by
  unfold bernoulliMatrix
  have hk := bernoulliKernel_isKernel (G := G) le_rfl zero_le_one
  obtain ⟨hst, h0, hV, hreach⟩ := transitionMatrix_isGood hG hk hr (G := G)
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  have h2 : fixationProbFrom (transitionMatrix G (bernoulliKernel G 0) r) T =
      limUnder atTop fun n => (transitionMatrix G (bernoulliKernel G 0) r ^ n) T univ := rfl
  rw [h2]
  have key := Matrix.limUnder_pow_apply_eq_of_harmonic hst (B := {U | U = ∅ ∨ U = univ})
    (fun b hb => by rcases hb with rfl | rfl; · exact h0
                    · exact hV) (fun U hU => ?_) (z := univ) (Or.inr rfl)
    (φ := fun U => if U = univ then 1 else 0) (fun U hU => ?_) (by simp)
    (fun b hb hbV => by simp [hbV]) T
  · simpa [hT] using key
  · obtain ⟨n, b, hb, hpos⟩ := hreach U (fun h => hU (Or.inl h)) (fun h => hU (Or.inr h))
    exact ⟨n, b, by simpa using hb, hpos⟩
  · have hUV : U ≠ univ := fun h => hU (Or.inr h)
    simp only [hUV, ↓reduceIte, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ]
    symm
    simp only [transitionMatrix, Matrix.of_apply]
    refine sum_eq_zero fun v _ => ?_
    split_ifs with hv
    · rw [sum_bernoulliKernel_mul (h := fun A => if U ∪ A = univ then (1 : ℝ) else 0)]
      simp [hUV]
    · refine mul_eq_zero_of_right _ (sum_eq_zero fun u _ => ?_)
      have : U.erase u ≠ univ := fun h => hUV (eq_univ_of_forall fun x => by
        have := h ▸ mem_univ x
        exact mem_of_mem_erase this)
      simp [this]

-- The critical proliferation parameter for a family of kernels with the four properties of
-- Bernoulli and binomial proliferation.
private theorem existsUnique_critical_of_family [Nonempty V] (hG : G.Connected) (hr : 0 < r)
    {q : ℝ → V → Finset V → ℝ} (hq : ∀ p ∈ Set.Icc (0 : ℝ) 1, IsKernel G (q p))
    (hcont : ∀ v A, Continuous fun p => q p v A)
    (hzero : ∀ v, fixationProbFrom (transitionMatrix G (q 0) r) {v} = 0)
    (hstrict : ∀ v p p', 0 ≤ p' → p' < p → p ≤ 1 →
      fixationProbFrom (transitionMatrix G (q p') r) {v} <
        fixationProbFrom (transitionMatrix G (q p) r) {v})
    {M : Matrix (Finset V) (Finset V) ℝ} (hone : ∀ v, fixationProbFrom M {v} ≤
      fixationProbFrom (transitionMatrix G (q 1) r) {v})
    (hMpos : 0 < meanFixationProb M) :
    ∃! pc : ℝ, pc ∈ Set.Ioc (0 : ℝ) 1 ∧
      meanFixationProb (transitionMatrix G (q pc) r) = meanFixationProb M ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        (pc < p → meanFixationProb M < meanFixationProb (transitionMatrix G (q p) r)) ∧
        (p < pc → meanFixationProb (transitionMatrix G (q p) r) < meanFixationProb M) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  -- the mean fixation probability is strictly increasing on `[0, 1]`
  have hmono : ∀ p p', 0 ≤ p' → p' < p → p ≤ 1 →
      meanFixationProb (transitionMatrix G (q p') r) <
        meanFixationProb (transitionMatrix G (q p) r) := by
    intro p p' hp' hpp hp
    simp only [meanFixationProb]
    refine div_lt_div_of_pos_right ?_ hN
    exact sum_lt_sum_of_nonempty univ_nonempty fun v _ => hstrict v p p' hp' hpp hp
  have hg0 : meanFixationProb (transitionMatrix G (q 0) r) = 0 := by
    simp only [meanFixationProb, hzero, sum_const_zero, zero_div]
  have hg1 : meanFixationProb M ≤ meanFixationProb (transitionMatrix G (q 1) r) := by
    simp only [meanFixationProb]
    exact div_le_div_of_nonneg_right (sum_le_sum fun v _ => hone v) hN.le
  -- the intermediate value theorem
  obtain ⟨pc, hpc, hgpc⟩ : ∃ pc ∈ Set.Icc (0 : ℝ) 1,
      meanFixationProb (transitionMatrix G (q pc) r) = meanFixationProb M :=
    intermediate_value_Icc zero_le_one (continuousOn_meanFixationProb hG hr hq hcont)
      ⟨by rw [hg0]; exact hMpos.le, hg1⟩
  have hpc0 : pc ≠ 0 := fun h => by
    rw [h, hg0] at hgpc
    linarith
  refine ⟨pc, ⟨⟨lt_of_le_of_ne hpc.1 (Ne.symm hpc0), hpc.2⟩, hgpc, fun p hp =>
    ⟨fun hlt => ?_, fun hlt => ?_⟩⟩, fun pc' ⟨hpc', hgpc', _⟩ => ?_⟩
  · rw [← hgpc]
    exact hmono p pc hpc.1 hlt hp.2
  · rw [← hgpc]
    exact hmono pc p hp.1 hlt hpc.2
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmono pc pc' hpc'.1.le h hpc.2
      rw [hgpc, ← hgpc'] at this
      exact lt_irrefl _ this
    · have := hmono pc' pc hpc.1 h hpc'.2
      rw [hgpc, ← hgpc'] at this
      exact lt_irrefl _ this

-- The fixation probability of the Moran process is that of `BirthDeathMoran`.
theorem fixationProb_birthDeath_eq (r : ℝ) :
    Domains.Biology.Ecology.BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1) =
      meanFixationProb
        (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)) :=
  rfl

/-- **Critical proliferation.** Let `G` be a connected finite simple graph with at least two
vertices and `r > 0`. Write `Φ^M` for the fixation probability of a single mutant placed at a
uniformly random vertex under the birth-death Moran process with mutant fitness `r`
(`BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1)`), and `Φ^β(p)` for the mean fixation
probability (`meanFixationProb`) of Bernoulli proliferation (`bernoulliMatrix G r p`) or of
binomial proliferation (`binomialMatrix G r p`). For each of the two there is a unique
`p_c ∈ (0, 1]` with `Φ^β(p_c) = Φ^M`, and for `p ∈ [0, 1]`, `Φ^M < Φ^β(p)` if `p > p_c` and
`Φ^β(p) < Φ^M` if `p < p_c`.

Source's version: Alcalde Cuesta, Guerberoff and Lozano Rojo state that for any undirected graph
and any `r > 0` there is a unique pair of critical values `p_c^B(r)` and `p_c^b(r)` with
`Φ^B_1(r, p_c^B) = Φ^M_1(r)` and `Φ^b_1(r, p_c^b) = Φ^M_1(r)` (Theorem 2.1, quoted from their
"Bernoulli and binomial proliferation on evolutionary graphs", J. Theor. Biol. 534 (2022)
110942), and add after it that proliferation is advantageous for mutants if `p > p_c` and
disadvantageous if `p < p_c`; the statement for connected graphs with at least two vertices,
`p_c ∈ (0, 1]` and the order on `[0, 1]` is derived here.

Source: F. Alcalde Cuesta, G. Guerberoff and Á. Lozano Rojo, "Absorption and fixation times for
evolutionary processes on graphs", R. Soc. Open Sci. 13 (2026) 260131, numbering of
arXiv:2601.09737v1 (the version read), Section 2, Theorem 2.1. -/
theorem existsUnique_criticalProliferation (hG : G.Connected) (hV : 2 ≤ Fintype.card V)
    (hr : 0 < r) :
    (∃! pc : ℝ, pc ∈ Set.Ioc (0 : ℝ) 1 ∧
      meanFixationProb (bernoulliMatrix G r pc) =
        Domains.Biology.Ecology.BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1) ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        (pc < p → Domains.Biology.Ecology.BirthDeathMoran.fixationProb G (fun _ => r)
          (fun _ => 1) < meanFixationProb (bernoulliMatrix G r p)) ∧
        (p < pc → meanFixationProb (bernoulliMatrix G r p) <
          Domains.Biology.Ecology.BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1))) ∧
    (∃! pc : ℝ, pc ∈ Set.Ioc (0 : ℝ) 1 ∧
      meanFixationProb (binomialMatrix G r pc) =
        Domains.Biology.Ecology.BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1) ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        (pc < p → Domains.Biology.Ecology.BirthDeathMoran.fixationProb G (fun _ => r)
          (fun _ => 1) < meanFixationProb (binomialMatrix G r p)) ∧
        (p < pc → meanFixationProb (binomialMatrix G r p) <
          Domains.Biology.Ecology.BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1))) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, w, huw⟩ : ∃ u w : V, u ≠ w := by
    by_contra hc
    push Not at hc
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr hc
    omega
  have : Nontrivial V := nontrivial_of_ne u w huw
  have hdeg : ∀ v, G.degree v ≠ 0 := fun v => (hG.preconnected.degree_pos_of_nontrivial v).ne'
  have hsingle : ∀ v : V, ({v} : Finset V) ≠ univ := fun v h => by
    have := congrArg card h
    rw [card_singleton, card_univ] at this
    omega
  rw [fixationProb_birthDeath_eq]
  have hM : Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1) =
      transitionMatrix G (moranKernel G) r := (transitionMatrix_moranKernel hdeg r).symm
  rw [hM]
  have hMk := moranKernel_isKernel hdeg
  have hMpos : 0 < meanFixationProb (transitionMatrix G (moranKernel G) r) := by
    have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    exact div_pos (sum_pos (fun v _ => fixationProbFrom_pos hG hMk hr moranKernel_spreads
      (singleton_ne_empty v)) univ_nonempty) hN
  have hone : ∀ v, fixationProbFrom (transitionMatrix G (moranKernel G) r) {v} ≤
      fixationProbFrom (bernoulliMatrix G r 1) {v} := fun v =>
    fixationProbFrom_le_bernoulli_one hG hr hMk {v}
  refine ⟨?_, ?_⟩
  · refine existsUnique_critical_of_family hG hr (q := fun p => bernoulliKernel G p)
      (fun p hp => bernoulliKernel_isKernel hp.1 hp.2) (fun v A => ?_)
      (fun v => fixationProbFrom_bernoulli_zero hG hr (hsingle v))
      (fun v p p' hp' hpp hp => fixationProbFrom_bernoulli_lt hG hr (hsingle v) hp' hpp hp)
      hone hMpos
    unfold bernoulliKernel
    split_ifs <;> fun_prop
  · have hzero : ∀ v, fixationProbFrom (transitionMatrix G (binomialKernel G 0) r) {v} = 0 :=
      fun v => by
        have := fixationProbFrom_bernoulli_zero (G := G) hG hr (hsingle v)
        rwa [← binomialMatrix_zero] at this
    have hone' : ∀ v, fixationProbFrom (transitionMatrix G (moranKernel G) r) {v} ≤
        fixationProbFrom (transitionMatrix G (binomialKernel G 1) r) {v} := fun v => by
      have := hone v
      rwa [← binomialMatrix_one] at this
    refine existsUnique_critical_of_family hG hr (q := fun p => binomialKernel G p)
      (fun p hp => binomialKernel_isKernel hp.1 hp.2) (fun v A => ?_) hzero
      (fun v p p' hp' hpp hp => fixationProbFrom_binomial_lt hG hr (hsingle v) hp' hpp hp)
      hone' hMpos
    unfold binomialKernel
    fun_prop

end Critical

end Domains.Biology.Ecology.ProliferationProcess
