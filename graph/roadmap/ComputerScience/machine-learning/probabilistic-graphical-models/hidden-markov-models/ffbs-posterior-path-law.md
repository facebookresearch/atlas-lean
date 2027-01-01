# Forward filtering with backward sampling draws the exact posterior path

Let $Z$ be the path drawn by the [backward sampling rule](backward-sampling-rows.md) for a
hidden Markov model on a finite set $S$, with nonnegative real weights, observations
$x_0,\ldots,x_T$ and positive final forward sum $L$. The terminal distribution and **every**
backward row are probability laws. For every $z\in S^{T+1}$, including paths of weight zero,

$$
\Pr(Z=z)=F(z)=\frac{w(z)}{L},\qquad
w(z)=\pi(z_0)e(z_0,x_0)\prod_{t=0}^{T-1}\bigl[a(z_t,z_{t+1})e(z_{t+1},x_{t+1})\bigr].
$$

Here $w$ is the [joint path weight](path-prob.md), and $L=\sum_z w(z)$. Posterior means this
normalized weight, or the conditional path probability when the weights define a probability
model. For $T=0$ the result just normalizes the initial weights times the first emissions.

Almost surely $\alpha_t(Z_t)>0$ for every $t$ and $D_t(Z_{t+1})>0$ for every $t<T$.
Thus the output law is the same for every choice of $q_*$. In particular, the sampler does not
divide by an emission weight at a state where it vanishes.

## Depends on

- [Hidden Markov model](hmm.md)
- [Hidden Markov models with nonnegative weights](nonneg.md)
- [Forward variables of a hidden Markov model](forward.md)
- [Backward sampling from forward weights](backward-sampling-rows.md)
- [Joint weight of a state path and the observations](path-prob.md)
- [Likelihood of the observations](likelihood.md)

## Proof depends on

- [The forward variables are path sums](forward-eq.md): each prefix of a path of positive weight
  contributes a positive summand at its endpoint.
- [The forward algorithm computes the likelihood](likelihood-eq-sum-forward.md): this identifies
  the final forward sum with the total path weight.

## Related topics

- [Posterior decoding](posterior-path.md) maximizes individual state marginals instead of sampling
  a joint path.

## Sources

- M. D. Rasmussen, M. J. Hubisz, I. Gronau and A. Siepel,
  [*Genome-wide inference of ancestral recombination graphs*](https://journals.plos.org/plosgenetics/article?id=10.1371/journal.pgen.1004342),
  PLOS Genetics 10(5) (2014), e1004342, pp. 20–21, equations (21)–(23) and the induction on
  sampled suffixes. The argument uses nonnegative local weights, not stochastic transition rows.
  The support condition makes explicit which conditionals are used.
