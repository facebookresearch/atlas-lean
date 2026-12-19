# Off-policy sampling for linear temporal-difference learning

Fix a stationary target policy in a stationary environment. Its Markov chain has states
$1,\ldots,N$ with $N\ge 1$ and transition matrix $P$. A transition from $s$ to $s'$ carries
a real reward with a law specified for that pair. Fix a discount $0\le\gamma<1$.

In the independent sampling scheme, each draw starts afresh: take $s$ with distribution
$d$, then $s'$ from row $s$ of $P$, then $r$ from the reward law for $(s,s')$.
The probabilities $d_s$ may vanish and need not be stationary for $P$.
Write $(s_k,s'_k,r_k)$ for independent draws with this same law, starting at $k=0$.

Assign to each state $s$ a column $\phi_s\in\mathbb R^n$ of $n$ real features.
The matrix $\Phi$ has rows $\phi_s^\top$. With parameter $\theta\in\mathbb R^n$ the
linear approximation to the target policy's state values is $V_\theta=\Phi\theta$.
For a draw put $\phi=\phi_s$, $\phi'=\phi_{s'}$ and define the
one-step temporal-difference (TD) error by

$$
\delta(\theta)=r+\gamma\theta^\top\phi'-\theta^\top\phi.
$$

For draw $k$ write $\phi_k=\phi_{s_k}$, $\phi'_k=\phi_{s'_k}$ and $\delta_k$ for the
error at $\theta_k$ on that draw. The population quantities, with expectations taken
entry by entry under the draw law whenever finite, are

$$
A=\mathbb E[\phi(\phi-\gamma\phi')^\top],\qquad
b=\mathbb E[r\phi],\qquad C=\mathbb E[\phi\phi^\top].
$$

## Depends on

- [Finite-state Markov chain with a given transition matrix](../../../../../Probability/markov-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Stochastic matrix](../../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Value of a Markov reward process](../../stochastic-policies-and-discounted-occupancy/mrp-value.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

None.

## Sources

- R. S. Sutton, H. R. Maei, D. Precup, S. Bhatnagar, D. Silver, C. Szepesvári and E. Wiewiora, [*Fast Gradient-Descent Methods for Temporal-Difference Learning with Linear Function Approximation*](https://icml.cc/2009/papers/546.pdf), ICML 2009, conference PDF, §2, equation (1) and the sampling and error definitions before (2); §3 for $\Phi$; §§5 and 6, Theorems 1 and 2 for $A,b,C$.
