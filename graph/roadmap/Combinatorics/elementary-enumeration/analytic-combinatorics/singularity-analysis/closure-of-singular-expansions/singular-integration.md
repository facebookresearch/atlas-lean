# Integration of a singular expansion

Let $D=D_{R,\theta}$ be the Delta domain $|z|<R$, $z\ne1$, $|\arg(z-1)|>\theta$, with $R>1$, $0<\theta<\pi/2$ and principal argument. Let $f$ be holomorphic on $D$. Write $(1-z)^{\alpha}=\exp(\alpha\operatorname{Log}(1-z))$ with the principal logarithm. Let $J$ be a nonnegative integer, $c_0,\ldots,c_J$ complex numbers and $\alpha_0,\ldots,\alpha_J,A$ real numbers different from $-1$. Suppose that

$$
f(z)=\sum_{j=0}^{J}c_j(1-z)^{\alpha_j}+O\bigl(|1-z|^{A}\bigr)\qquad(z\longrightarrow1,\ z\in D).
$$

Let $F(z)=\int_0^z f(t)\,dt$, with the integral along the straight segment. This primitive is holomorphic on $D$. Its expansion as $z\to1$ within $D$ depends on $A$:

1. If $A<-1$, then

    $$
    F(z)=-\sum_{j=0}^{J}\frac{c_j}{\alpha_j+1}(1-z)^{\alpha_j+1}+O\bigl(|1-z|^{A+1}\bigr).
    $$

2. If $A>-1$, then

    $$
    F(z)=-\sum_{j=0}^{J}\frac{c_j}{\alpha_j+1}(1-z)^{\alpha_j+1}+L_0+O\bigl(|1-z|^{A+1}\bigr),
    $$

    where

    $$
    L_0=\sum_{j:\ \alpha_j<-1}\frac{c_j}{\alpha_j+1}+\int_0^1\Bigl(f(t)-\sum_{j:\ \alpha_j<-1}c_j(1-t)^{\alpha_j}\Bigr)\,dt .
    $$

    This last integral converges along the real interval up to its endpoint $1$.

Neither case treats a logarithmic primitive at exponent $-1$.

## Depends on

- [Delta domains](../transfer-theorems/delta-domain.md)
- [Algebraic and logarithmic model functions](../transfer-theorems/algebraic-logarithmic-models.md)

## Proof depends on

- [Fundamental theorem of contour integration](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/residues-and-the-argument-principle/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), first edition, Cambridge University Press, 2009: Definition VI.1, p. 389; §VI.10.1, Theorem VI.9, (54)–(55), p. 420; proof, Fig. VI.15 and the straight segment in case (i), p. 421, and the endpoint integral in case (ii), p. 422. The proof changes the integration path on p. 421; it does not give a winding-number proof for this domain.
