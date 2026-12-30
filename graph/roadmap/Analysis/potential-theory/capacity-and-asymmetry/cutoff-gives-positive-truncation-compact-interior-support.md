# A cutoff gives a positive Sobolev truncation compact interior support

**Lemma (Kinnunen, proof of Theorem 4.34, step (2)).** Let $\Omega,G\subset\mathbb R^n$ be open, with $n\ge 1$, and let $1\le p<\infty$. Let $u$ be a bounded, nonnegative, compactly supported representative of a function in $W^{1,p}(\mathbb R^n)$. Suppose that $u$ is continuous on $\mathbb R^n\setminus G$ in the relative topology and vanishes on $(\mathbb R^n\setminus\Omega)\setminus G$. If $v$ is a representative of a function in $W^{1,p}(\mathbb R^n)$ with $0\le v\le 1$ and $v=1$ on $G$, then for every $0<\varepsilon<1$ the function

$$
w(x)=(1-v(x))\max\{u(x)-\varepsilon,0\}
$$

has compact support contained in $\Omega$. Here the support is the closure in $\mathbb R^n$ of the set where the given representative is nonzero.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof sketch

The factor $1-v$ makes $w$ vanish on the open set $G$. If $x$ lies outside both $\Omega$ and $G$, then $u(x)=0$. By relative continuity there is a ball about $x$ on whose part outside $G$ one has $u<\varepsilon$. The truncation vanishes on that part and the cutoff makes $w$ vanish on the rest of the ball. Thus every point outside $\Omega$ has a neighborhood on which $w$ vanishes. The support of $w$ is therefore contained in $\Omega$, and it is compact because it is a closed subset of the compact support of $u$.

## Proof depends on

- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.5, proof of Theorem 4.34, step (2), p. 115](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=118).
