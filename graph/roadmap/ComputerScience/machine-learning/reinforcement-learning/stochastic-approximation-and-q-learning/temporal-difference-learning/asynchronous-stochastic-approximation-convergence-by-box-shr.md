# Asynchronous stochastic approximation: convergence by box shrinking

This node collects the two convergence theorems of Tsitsiklis for the asynchronous iteration
$x_i(t+1) = x_i(t) + \alpha_i(t)\bigl(F_i(x^i(t)) - x_i(t) + w_i(t)\bigr)$ in $\mathbb{R}^n$, where component
$i$ is updated with step size $\alpha_i(t)$ (zero when not updated), possibly from outdated
information $x^i(t)$, and $w_i(t)$ is noise.

## Expansion

The common-hypotheses page records the delayed iteration and Assumptions 1–3. The linked Theorem 2 gives convergence under Assumption 4 and almost-sure boundedness. The linked Theorem 3 gives convergence when $F$ is Borel measurable and satisfies Assumption 5, a weighted pseudocontraction toward the fixed point, and uses the separate boundedness theorem. These pages cover the mathematical prerequisites. This overview does not itself state a single mathematical result; it requires either replacement with an atomic statement or retirement as a formalization target.

## Proof depends on


- [Boundedness of asynchronous stochastic-approximation iterates](boundedness-of-asynchronous-stochastic-approximation-iterate.md)
- [Tsitsiklis (1994), Theorem 2](../stochastic-approximation-and-temporal-difference/ae-tendsto-of-monotone.md)
- [Tsitsiklis (1994), Theorem 3](../stochastic-approximation-and-temporal-difference/ae-tendsto-of-contraction.md)

## Depends on

- [Common hypotheses for asynchronous stochastic approximation](async-stochastic-approximation-hypotheses.md)

## Sources

- J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16 (1994) 185–202, Section 2: the iteration, Assumptions 1–5 (pp. 188–189) and Theorems 2 and 3 (p. 189). <https://www.mit.edu/~jnt/Papers/J052-94-jnt-q.pdf>
