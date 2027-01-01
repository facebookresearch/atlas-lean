# Angular polynomials from rotation-averaged correlations

Let $N\ge2$. Write $f(x)=P(e^{ix})=\sum_{j=0}^N a_j e^{ijx}$ for the boundary values of a complex polynomial on the unit disk. The unknown is the polynomial up to rotation of its argument: $P(z)$ and $P(e^{i\theta}z)$ are equivalent. The observation of order $r+s$ with $r$ unbarred and $s$ barred factors is the **complex** function

$$C_{r,s}(u,v)=\frac1{2\pi}\int_0^{2\pi}\prod_{i=1}^{r} f(x+u_i)\prod_{j=1}^{s}\overline{f(x+v_j)}\,dx.$$

All offsets are labeled and independently chosen, an empty product is one, and the same unknown rotation acts on every factor. Data through order $m$ include every $C_{r,s}$ with $1\le r+s\le m$; in particular they are not limited to $r=s$, nor are the phases of the correlations discarded.

**Sharp uniform order.** The data through order $2N-1$ determine every such polynomial up to rotation. In each offset it suffices to sample the $N+1$ angles $2\pi h/(N+1)$, $0\le h\le N$. For arbitrary support the order cannot be lowered, even with continuous noiseless offsets: on the two frequencies $N-1,N$ all orders below $2N-1$ can leave different rotation orbits indistinguishable.

**Exact ambiguity at lower order.** For $m\ge2$, the data determine $a_0$, the nonzero positive-frequency support $S=\{j\ge1:a_j\ne0\}$, and all coefficient magnitudes. Put

$$L=\{c\in\mathbb Z^S:\textstyle\sum_{j\in S}j c_j=0\},\qquad L_m=\langle c\in L:\textstyle\sum_{j\in S}|c_j|\le m\rangle_{\mathbb Z}.$$

Fix any polynomial giving the data. Its partners (the polynomials of degree at most $N$ giving the same data), modulo rotation, are in bijection with the characters $\operatorname{Hom}(L/L_m,\mathbb S^1)$. Here the unit circle is multiplicative and the lattices are additive. More precisely this character group acts freely and transitively on the partner orbits. Thus uniqueness holds exactly when $L_m=L$, as **integer lattices**. The constant polynomial (including zero) is covered by $S=\varnothing$.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../convolutions-and-translates-on-the-circle/t.md)

## Proof depends on

- [Fourier inversion on a finite abelian group](../../../discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-inversion.md)
- [Smith normal form with a divisibility chain](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/exists-smith-normal-form-dvd-chain.md)
- [Bézout’s identity for a greatest common divisor](../../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md)

## Related topics

- [Fourier correlation series of a continuous function on the circle](circle-correlation-has-sum.md): computes a Fourier coefficient of the pointwise squared modulus as a sum over frequency pairs.

## Expansion

A good expansion links:

- The expansion of $C_{r,s}$ as a trigonometric polynomial whose coefficients are the balanced products $\prod_a a_{j_a}\prod_b\overline{a_{k_b}}$ with $\sum_a j_a=\sum_b k_b$.
- Recovery of each $C_{r,s}$ from its samples at the angles $2\pi h/(N+1)$, $0\le h\le N$, in each offset.
- Recovery of $a_0$, the support $S$ and all magnitudes $|a_j|$ from the data through order $2$.
- The description of the partners as $a_0+\sum_{j\in S}h_ja_jz^j$ with $h\in(\mathbb S^1)^S$ trivial on $L_m$, and of rotations as the $h$ with $h_j=e^{ij\theta}$.
- The isomorphism between these $h$ modulo rotations and $\operatorname{Hom}(L/L_m,\mathbb S^1)$.
- A nonzero finitely generated abelian group has a nontrivial character to $\mathbb S^1$.
- Every $c\in L$ is a sum of elements of $L$ with $\sum_j|c_j|\le 2N-1$, so $L_{2N-1}=L$.
- The example $z^{N-1}+z^N$ and $z^{N-1}+e^{i\pi/(N-1)}z^N$, with equal data below order $2N-1$ and different rotation orbits.
- [Fourier inversion on a finite abelian group](../../../discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-inversion.md)
- [Smith normal form with a divisibility chain](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/exists-smith-normal-form-dvd-chain.md)
- [Bézout’s identity for a greatest common divisor](../../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.19), printed p. 162, for the convention: complex Fourier coefficients as averages over one period. The main result is derived here.
