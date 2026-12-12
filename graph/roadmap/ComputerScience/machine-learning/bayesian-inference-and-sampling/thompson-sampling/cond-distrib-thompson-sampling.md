# Conditional allocation of Bernoulli Thompson sampling in the canonical bandit model

Let
$\nu$ be any stochastic bandit with $k \ge 1$ arms (its rewards need not be binary), let
$\mathbb{P}$ be the canonical law of $n$ rounds of `thompsonSampling` on $\nu$, let $u < n$, and
let $A_{u+1}$ be the arm of round $u + 1$ and $H_u$ the history of the first $u$ rounds. For every
arm $i$ and for almost every history $h$ of $u$ rounds under the canonical law of $u$ rounds,

$$\mathbb{P}(A_{u+1} = i \mid H_u = h) = \Pi_h(\{q : q_j < q_i \text{ for all } j \ne i\}).$$

Here the left side is the conditional law `condDistrib` of $A_{u+1}$ given $H_u$, defined up to
almost sure equality, and
$\Pi_h = \bigotimes_j \mathrm{Beta}(1 + s_j(h), 1 + (n_j(h) - s_j(h)))$ on $\mathbb{R}^k$, where
$s_j(h)$ and $n_j(h)$ are the success and pull counts of arm $j$; every reward other than $1$
counts as a failure.

## Sources

- S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, DOI 10.1145/3088510; corrected author copy http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 (pp. A:3–A:4) (probability matching in the Bernoulli model) and Algorithm 1 (p. A:4); the source does not state this conditional-law formulation, nor for arbitrary reward laws.
