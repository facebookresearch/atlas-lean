# Laplace expansion at a finite-order minimum of a smooth real phase

**Coefficients.** Fix an integer $k\ge2$, complex numbers $c_k\ne0,c_{k+1},c_{k+2},\dots$ and $b_0,b_1,\dots$. In the ring of formal power series let

$$Y(x)=x\Big(1+\sum_{i\ge1}\frac{c_{k+i}}{c_k}\,x^i\Big)^{1/k},$$

with the binomial series of exponent $1/k$ (constant term $1$), let $X(Y)$ be its compositional inverse, and define $a_0,a_1,\dots$ by the formal identity $\sum_{j\ge0}a_jY^j=\big(\sum_{j\ge0}b_jX(Y)^j\big)\,X'(Y)$. If $b_j=0$ for all $j<\ell$ and $b_\ell\ne0$, then $a_j=0$ for $j<\ell$, each $a_j$ with $j\ge\ell$ is a polynomial, depending only on $k,\ell,j$, in $b_\ell,\dots,b_j$, $c_k^{-1}$ and $c_{k+1},\dots,c_{k+j-\ell}$, and

$$a_\ell=b_\ell,\qquad a_{\ell+1}=b_{\ell+1}-\frac{\ell+2}{k}\,\frac{c_{k+1}}{c_k}\,b_\ell .$$

**Expansion.** Let $\varepsilon>0$, let $k\ge2$, $M\ge k$ and $0\le\ell\le M-1$ be integers, and let $\phi$ be a real-valued infinitely differentiable function on an open interval containing $[0,\varepsilon]$ with $\phi(x)>0$ for $0<x\le\varepsilon$. Put $c_j=\phi^{(j)}(0)/j!$ and assume $c_j=0$ for $j<k$ and $c_k\ne0$ (so $c_k>0$). Let $A:[0,\varepsilon]\to\mathbb C$ be Lebesgue integrable with

$$A(x)=\sum_{j=\ell}^{M-1}b_jx^j+O(x^M)\qquad(x\to0^+),$$

with $b_\ell\ne0$, and set $b_j=0$ for $j<\ell$ and for $j\ge M$ (the values $a_j$ with $j<M$ do not depend on the latter choice). With $C(k,j)=\Gamma\big((1+j)/k\big)/k$ and positive real roots, as $\lambda\to+\infty$,

$$\int_0^\varepsilon A(x)\,e^{-\lambda\phi(x)}\,dx=\sum_{j=\ell}^{M-1}a_j\,C(k,j)\,(c_k\lambda)^{-(1+j)/k}+O\!\left(\lambda^{-(1+M)/k}\right).$$

## Proof depends on

- [Laplace expansion with a monomial phase](monomial-phase-laplace-expansion.md)
- [Big-O bound for a Laplace integral at a finite-order zero](laplace-integral-big-o-bound.md)
- [Change of variables in the Lebesgue integral on the line](../../../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)
- [Inverse function theorem on manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/of-is-invertible-mfderiv.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, Ch. 4, §4.1, Theorem 4.6, (4.6)–(4.7), and its proof with the substitution (4.8), the inverse series (4.9) and the low-order computation (4.10)–(4.11), printed pp. 111–113; Lemma 4.5 (series inversion), printed pp. 110–111; complex amplitudes by linearity, opening paragraph of §4.2, printed p. 113. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
