# Rare transitions between absorbing states

Consider a finite continuous-time Markov chain with rate matrix $Q_0$ and a
nonempty set $R$ of absorbing states reached almost surely from every other state.
Perturb its generator to $Q_0+\varepsilon Q_1$, where the fixed real matrix $Q_1$
has zero row sums and the result is a rate matrix for all sufficiently small
$\varepsilon>0$. Start at a fixed state in $R$. As $\varepsilon$ decreases to
zero, observe the chain at times $t/\varepsilon$. The last state of $R$ visited
and the trace that counts only time in $R$ have the same limiting
finite-dimensional distributions. The limit is a chain on $R$
with the same starting state. Its rate from $g$ to $h\ne g$ is the direct rate
$Q_1(g,h)$ plus each rate $Q_1(g,y)$ to a state $y$ outside $R$ weighted by the
probability of absorption at $h$ from $y$ under $Q_0$.

## Idea

Imagine two ways of recording a visit outside $R$. One observer keeps the last
state on the screen until the chain returns. The other cuts the whole visit out
of the recording. At a fixed time they may see different states, even if the
visit was short. The clock bound measures this discrepancy. On the accelerated
time scale the number of excursions up to a fixed time stays tight and the total
time cut out tends to zero in probability.

## Statements

- [Rare-transition limit for the last visit and the trace](last-visit-limit.md)
- [First entrance into a set of a finite continuous-time chain](first-entrance.md)
- [Schur-complement generator of an occupation-time trace](trace-generator.md)
- [Stability of the scaled trace generator under rare exits](scaled-generator.md)
- [Excursion counts and the error from deleting time outside a set](clock-error.md)

## In Mathlib

- [Injectivity and invertibility of a square matrix](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L358 "Matrix.mulVec_injective_iff_isUnit")
- [Continuity of the determinant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/Matrix.lean#L213 "Continuous.matrix_det")
- [Continuity of the exponential in a complete normed algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L507 "NormedSpace.exp_continuous")

## Sources

- The finite-state results are derived here. For a related discrete-time limit, see [Möhle's lemma](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/mohle-s-separation-of-timescales-lemma-for-finit.md).
- Background motivation only: N. Champagnat, [*A microscopic interpretation for adaptive dynamics trait substitution sequence models*](https://ideas.repec.org/a/eee/spapps/v116y2006i8p1127-1160.html), Stochastic Processes and their Applications 116 (2006), 1127–1160 (not read; unverified).
