# Almost sure convergence of linear TD($\lambda$) on a finite chain

Let $(i_t)_{t\ge 0}$ be a single trajectory, from any initial state $i_0\in S$, of an irreducible, aperiodic Markov chain on a nonempty finite set $S$ with transition matrix $P$ and stationary probability $\pi$. Fix transition costs $g:S\times S\to\mathbb R$, discount $0<\gamma<1$ and $\lambda\in[0,1]$. For a positive integer $K$, let $\Phi$ be a real matrix with rows $\phi(i)^\top$ indexed by $i\in S$ and $K$ linearly independent columns, where $\phi(i)\in\mathbb R^K$.

Choose positive nonincreasing step sizes $\alpha_t$ in advance, with $\sum_{t\ge 0}\alpha_t=\infty$ and $\sum_{t\ge 0}\alpha_t^2<\infty$. Starting with any $r_0\in\mathbb R^K$ and $z_{-1}=0$, set for $t\ge 0$

$$
\begin{aligned}
z_t&=\gamma\lambda z_{t-1}+\phi(i_t),\\
d_t&=g(i_t,i_{t+1})+\gamma\phi(i_{t+1})^\top r_t-\phi(i_t)^\top r_t,\\
r_{t+1}&=r_t+\alpha_t d_t z_t.
\end{aligned}
$$

Then $r_t$ converges almost surely to the unique $r^*$ solving

$$
\Phi r^*=\Pi T^{(\lambda)}(\Phi r^*),
$$

where $T^{(\lambda)}$ is the return operator and $\Pi$ projects onto the column span of $\Phi$ in the norm weighted by $\pi$.

## Expansion

- Compute the stationary mean of the update direction with the trace summed over the infinite past (equation (5) and Lemmas 7 and 8).
- Show that the linear part $A$ of this mean satisfies $u^\top A u<0$ for every nonzero parameter vector $u$ (Lemma 9 and §VI).
- Supply the stochastic approximation result for affine updates driven by a Markov process (Theorem 2, p. 683) with its moment and mixing hypotheses. The paper states this result without proof, as a special case of a theorem from its reference [19].
- Verify these hypotheses for the chain augmented by the trace, including the initial trace and the case $\lambda=0$ (§§VI and VII).

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Finite-state Markov chain with a given transition matrix](../../../../../Probability/markov-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Stochastic matrix](../../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Irreducible stochastic matrix](../../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Stationary distribution](../../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [Stationary norm and TD($\lambda$) return operator](td-lambda-return-operator.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Span of a set of vectors](../../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Nearest-point projection onto a convex set](../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection.md)

## Proof depends on

- [Projected TD($\lambda$) fixed point and approximation error](projected-td-lambda-fixed-point.md)
- [The convergence theorem](../../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/exists-tv-dist-pow-le.md)

## Sources

- J. N. Tsitsiklis and B. Van Roy, [*An Analysis of Temporal-Difference Learning with Function Approximation*](https://www.mit.edu/~jnt/Papers/J063-97-bvr-td.pdf), IEEE Transactions on Automatic Control 42(5), 674-690 (1997), §II, pp. 675-676 (recursion), §III-A and B, p. 677 (projection and operator), §IV, Assumptions 1-4 and Theorem 1, parts 2 and 3, p. 679 (convergence and limit), §V, pp. 682-683 (stationary trace, mean update and stochastic approximation), and §§VI and VII, pp. 683-685 (proof and finite-state case).
