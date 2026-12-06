# The centered Poisson equation for a finite irreducible Markov chain

Let $S$ be a finite nonempty set, $P$ an irreducible stochastic matrix on $S$, and $\pi$ a stationary probability vector for $P$. For $h:S\to\mathbb R$ write $(Ph)(x)=\sum_{y\in S}P(x,y)h(y)$ and $\pi(h)=\sum_{x\in S}\pi(x)h(x)$.

For every $f:S\to\mathbb R$ with $\pi(f)=0$, there is a unique $g:S\to\mathbb R$ satisfying

$$(I-P)g=f,\qquad \pi(g)=0.$$

Without the normalization $\pi(g)=0$, all solutions differ by constants. No aperiodicity is required.

## Depends on

- [Irreducible stochastic matrix](../markov-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Stationary probability vector](../markov-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)

## Proof depends on

- [Harmonic vectors of a finite irreducible stochastic matrix are constant](../markov-chains/convergence-theorem-for-finite-markov-chains/exists-const-of-mul-vec-eq-self.md)
- [Rank–nullity theorem](../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Proof

The kernel of $I-P$ consists of the constants. Indeed, if $Ph=h$ and $x$ is a maximizer of $h$, the row average at $x$ can attain $h(x)$ only if $h(y)=h(x)$ on every positive transition $P(x,y)>0$. Repeat at each such $y$ and use irreducibility to propagate the maximum to all states. Conversely, row sums of $1$ make every constant harmonic.

Stationarity gives $\pi((I-P)h)=0$ for every $h$. The range of $I-P$ therefore lies in $\ker\pi$. Its dimension is $|S|-1$ by rank–nullity, since the kernel is one-dimensional. The hyperplane $\ker\pi$ also has dimension $|S|-1$, since $\pi(\mathbf 1)=1$. Thus the range is exactly $\ker\pi$. Given a solution $g_0$ for a centered $f$, subtract the constant $\pi(g_0)$ to normalize it. Any two normalized solutions differ by a constant with $\pi$-mean zero, hence agree.

## Sources

- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd edition, Cambridge University Press (2009), Chapter 17 (the Poisson equation for centered observables).
- P. W. Glynn and A. Infanger, *Solving Poisson’s Equation: Existence, Uniqueness, Martingale Structure, and CLT*, [arXiv:2202.10404v1](https://arxiv.org/pdf/2202.10404), Introduction, equation (1.1), and §2, Theorem 1. The proof here is finite-dimensional and does not use an infinite-series representation.
