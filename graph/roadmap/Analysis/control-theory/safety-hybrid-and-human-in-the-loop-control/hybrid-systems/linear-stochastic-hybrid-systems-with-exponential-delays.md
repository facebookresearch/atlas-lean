# Linear stochastic hybrid systems with exponential delays

A **linear stochastic hybrid system with exponential delays** consists of

- a finite set of locations and finitely many real variables $x_1, \dots, x_n$;
- for each location $\ell$ and each $i$ a positive integer $a_{\ell, i}$, the *slope* of $x_i$ in $\ell$;
- a finite set of edges, each with a source and a target location, a *guard*, which is a finite conjunction of linear inequalities, strict or not, between
  integer combinations of the variables and integers, and a set of variables that it *resets* to $0$.

For each location $\ell$, every point of $[0, \infty)^n$ satisfies the guard of at least one edge with source $\ell$. A **state** is a pair of a location and a
point of $[0, \infty)^n$.

From a state $(\ell, x)$ the system makes a random step: a delay $T$ is drawn from the exponential distribution with mean $1$, the point becomes
$x' = x + T (a_{\ell, 1}, \dots, a_{\ell, n})$, one of the edges with source $\ell$ whose guard holds at $x'$ is drawn uniformly, the variables that it
resets are set to $0$, and the location becomes the target of the edge. All draws are independent. So the states after $0, 1, 2, \dots$ steps form a Markov chain. For a state $s$ and a set $B$
of locations, $\Pr_s(\mathsf{F} B)$ is the probability that the chain started at $s$ visits a location in $B$.

The data are finite: a system, a state with rational coordinates and a set of locations are encoded as a word over a finite alphabet by listing the integers and rationals in binary, so these systems can be inputs of algorithms.

## Expansion

- Compare this class with the stochastic hybrid systems of Patricia Bouyer, Thomas Brihaye, Mickael Randour, Cédric Rivière and Pierre Vandenhove, *Decisiveness of stochastic systems and its application to hybrid models*, GandALF 2020, EPTCS 326, Definitions 3.1 and 3.3 in Section 3.

## Depends on

- [A probability law at every input](../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md): Markov kernels.
- [Canonical Markov chain measure](../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-measure.md): the canonical Markov chain measure on the path space $S^{\mathbb N}$ of a Markov kernel, from the Ionescu–Tulcea theorem.
- [Moments of the exponential law](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-pow-exp-measure.md): the exponential law $\operatorname{Exp}(r)$, with density $re^{-rx}$ on $[0,\infty)$.

## Proof depends on

- [The step of a linear stochastic hybrid system is a Markov kernel](the-step-of-a-linear-stochastic-hybrid-system-is-a-markov-kernel.md): the random step is a Markov kernel on the state space.
- [Measurable cylinders generate the product σ-algebra](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-cylinders-generate-the-product-sigma-algebra.md): measurable cylinders generate the product $\sigma$-algebra on the path space.

## Sources

- The class of systems is defined here.
