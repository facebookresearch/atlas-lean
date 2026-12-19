# Taylor coefficient recursion for a scalar analytic differential equation

Let $w$ solve $w'=f(z,w)$ with $w(a)=b$, where $f$ is scalar-valued and analytic on a domain containing $(a,b)$. Starting with $F_1(z,v_0)=f(z,v_0)$, define $F_{j+1}$ for $j\ge1$ by

$$
F_{j+1}(z,v_0,\ldots,v_j)=\partial_z F_j(z,v_0,\ldots,v_{j-1})+
\sum_{k=0}^{j-1}v_{k+1}\,\partial_{v_k}F_j(z,v_0,\ldots,v_{j-1}).
$$

Put $d_0=b$ and $d_j=F_j(a,d_0,\ldots,d_{j-1})$ for $j\ge1$. Then $d_j=w^{(j)}(a)$, so the coefficient of $(z-a)^j$ in $w$ is $d_j/j!$.

## Depends on

- [Analytic initial-value problem in the complex domain](analytic-initial-value-problem.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [The divided differences at the base point are the Taylor coefficients](../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/iterate-dslope-self.md)

## Proof depends on

- [Existence disc for a scalar analytic initial-value problem](existence-disc-for-an-analytic-initial-value-problem.md)

## Expansion

Attach the chain rule for a holomorphic function of several variables along a holomorphic curve, used to differentiate the equation in Theorem 4.3, p. 115.

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §4.1, Theorem 4.3, (4.18)–(4.19), p. 115, and the expansion (4.4), p. 112. The existence-disc theorem supplies the analytic solution; for a solution already given, the recursion follows by differentiation and the chain rule, not from the radius estimate.
