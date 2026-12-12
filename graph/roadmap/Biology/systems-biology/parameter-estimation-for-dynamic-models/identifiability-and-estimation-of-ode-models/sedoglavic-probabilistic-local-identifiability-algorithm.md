# Sedoglavic theorem: local algebraic observability and identifiability are testable by a probabilistic polynomial-time algorithm

Local algebraic observability, and hence local structural identifiability with parameters treated as constant states, can be tested by a probabilistic algorithm whose running time is polynomial in the size of the system.

Let $x'=f(x,u)$, $y=g(x,u)$ with $f,g$ given by straight-line programs of size $L$ computing rational functions, $n$ states, $m$ inputs and $p$ outputs; parameters are appended as states with zero derivative. The system is locally algebraically observable if the rank of the Jacobian, with respect to $x$, of the outputs and their first $n$ time derivatives equals $n$ at a generic point.

**Theorem (Sedoglavic, 2002).** Under the hypotheses above, there is a probabilistic algorithm that decides local algebraic observability, and returns the observable and non-observable variables, with arithmetic complexity polynomial in $L$, $n$, $m$ and $p$, and probability of error at most a prescribed $\varepsilon\in(0,1)$ obtained by choosing random points from a finite set of size proportional to $1/\varepsilon$ times a degree bound:

$$
\Pr[\text{wrong answer}]\le\varepsilon,\qquad \text{cost}=\mathrm{poly}(L,n,m,p)\cdot\log\tfrac1\varepsilon .
$$

The rank test is the Hermann-Krener observability rank condition; the algorithm computes truncated power-series solutions at a random specialization by Newton iteration and bounds the error with the Schwartz-Zippel lemma, which is why the answer is correct with high probability rather than always.

## Depends on

None.

## Proof depends on

- [Hermann–Krener nonlinear observability rank condition](../../../../Physics/classical-mechanics/robot-estimation-and-slam/hermann-krener-nonlinear-observability-rank-condition.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Algebraic observability and the observability rank condition for rational systems.
2. Computation of truncated output power series by Newton iteration.
3. Random specialization and error bound via degree estimates and the Schwartz-Zippel lemma.
4. Complexity analysis yielding polynomial cost.

## Sources

- [A. Sedoglavic, *A probabilistic algorithm to test local algebraic observability in polynomial time*, Journal of Symbolic Computation 33(5) (2002), 735-755.](https://doi.org/10.1006/jsco.2002.0532)
