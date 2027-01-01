# Covering number of the LSVI-UCB value class

Let $\mathcal{A}$ be a finite set, $\phi \colon \mathcal{S} \times \mathcal{A} \to \mathbb{R}^d$ with $\lVert \phi(x, a) \rVert_2 \le 1$ for all $(x, a)$, and $L, B \ge 0$, $\lambda > 0$, $H \in \mathbb{R}$. Let $\mathcal{V}$ be the class of the functions

$$
V(x) = \min\Bigl\{ \max_{a \in \mathcal{A}} \Bigl[ w^{\mathsf T} \phi(x, a) + \beta \sqrt{\phi(x, a)^{\mathsf T} \Lambda^{-1} \phi(x, a)} \Bigr],\ H \Bigr\}
$$

with $w \in \mathbb{R}^d$, $\lVert w \rVert_2 \le L$, $\beta \in [0, B]$ and $\Lambda$ symmetric with smallest eigenvalue at least $\lambda$, as in [LSVI-UCB](lsvi-ucb.md). For every $\varepsilon > 0$ there is a set of at most $N_\varepsilon$ functions on $\mathcal{S}$ such that every $V \in \mathcal{V}$ is within $\varepsilon$ in the sup norm of one of them, where

$$
\log N_\varepsilon \le d \log\Bigl(1 + \frac{4L}{\varepsilon}\Bigr) + d^2 \log\Bigl(1 + \frac{8 \sqrt d\, B^2}{\lambda \varepsilon^2}\Bigr) .
$$

Replacing each of these functions that is within $\varepsilon$ of some member of $\mathcal{V}$ by such a member gives a $2\varepsilon$-cover of $\mathcal{V}$ by members of $\mathcal{V}$ with at most $N_\varepsilon$ elements.

## Depends on

- [LSVI-UCB](lsvi-ucb.md)

## Proof depends on

- [Volumetric covering bound for Euclidean balls](../../../../../../Analysis/banach-spaces/geometry-of-banach-spaces/metric-and-nonlinear-geometry/euclidean-ball-net.md)

## Expansion

A good expansion adds the version for a sequence of bonus multipliers and for classes without the cap at $H$.

## Sources

- The proof is derived here. The bound is Lemma D.6 of C. Jin, Z. Yang, Z. Wang and M. I. Jordan, "Provably Efficient Reinforcement Learning with Linear Function Approximation", COLT 2020, in the
  numbering of arXiv:1907.05388v2, <https://arxiv.org/abs/1907.05388v2> (not read; unverified).
