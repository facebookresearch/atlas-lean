# Fourier modes of transfer by a finite Blaschke product

This result treats **finite Blaschke products** $B(z)=c\,z^d\prod_{k=1}^{N-d}\frac{z-a_k}{1-\bar a_kz}$ with $|c|=1$, integers $N\ge2$ and $1\le d\le N$, and $0<|a_k|<1$ (repeated zeros allowed): $N$ is the degree of $B$, $B(0)=0$, and $d$ is the multiplicity of the zero at the origin. Give the unit circle normalized arclength $dm=d\theta/(2\pi)$ and write $b=B'(0)$. For an integrable density $f$ define its transfer by averaging over the preimages of a boundary point $w$:

$$
 (Tf)(w)=\sum_{B(\zeta)=w}\frac{f(\zeta)}{|B'(\zeta)|},\qquad |w|=1.
$$

There are $N$ distinct terms, their positive weights sum to one, and $T$ is the adjoint on $L^2(m)$ of the isometry $Uh=h\circ B$. For $m_0\ge1$ write $V_{m_0}=\operatorname{span}\{z,z^2,\ldots,z^{m_0}\}$ on the circle, excluding the constant. This space is invariant under $T$; if $[z^n]$ denotes the Taylor coefficient at zero, then

$$
 T(z^n)=\sum_{j=1}^n\overline{[z^n]B(z)^j}\,z^j.
$$

- If $b\ne0$, the restriction has simple eigenvalues $\bar b,\bar b^2,\ldots,\bar b^{m_0}$. For some finite $C(B,m_0)$ and all $k\ge0$, $|b|^k\le\|T^k|_{V_{m_0}}\|\le C(B,m_0)|b|^k$; the rate is sharp.
- If $b=0$, then $d\ge2$ and $\operatorname{rank}(T^k|_{V_{m_0}})=\lfloor m_0/d^k\rfloor$. Hence the least iterate killing *all* these modes is $\lfloor\log_d m_0\rfloor+1$.

On the full $L^2(m)$, $T^k f$ converges in norm for each fixed $f$ to its constant mean $\Pi f=\int f\,dm$. Yet $\|T^k-\Pi\|=1$ for every $k\ge1$. Thus neither the finite-dimensional decay constant nor finite extinction gives uniform convergence on the mean-zero unit ball.

## Depends on

- [Blaschke factors](blaschke-factor.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Adjoint preserves the operator norm](../../../operator-theory/bounded-operators/douglas-factorization-lemma/norm-adjoint.md)

## Expansion

A good expansion links:

- A page stating that a finite Blaschke product of degree $N$ maps the unit circle onto itself with exactly $N$ preimages of each point and with angular derivative $|B'|=\sum_a(1-|a|^2)/|z-a|^2$ over its zeros $a$ (with multiplicity).
- A page for the change of variables $\int(Tf)\,h\,dm=\int f\,(h\circ B)\,dm$ for this transfer, including invariance of $m$ under $B$.
- A page for the mean value property $\int g\,dm=g(0)$ of a function holomorphic on a neighborhood of the closed unit disk.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5, (4.5.18)–(4.5.22), printed p. 162, for the complex Fourier modes and coefficients on the circle.

The main result is derived here.
