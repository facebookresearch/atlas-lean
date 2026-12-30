# Imaginary part of the Weyl coefficient and the scalar spectral measure

Let $A$ be the separated self-adjoint Sturm–Liouville realization on $(a,b)$ with regular left endpoint and weight $r\,dx$. Use the normalized right solution $u_b(z)=c(z)+m_b(z)s(z)$. The left traces of $s$ and $c$, in the order value and quasi-derivative $f^{[1]}=pf'$, are $(\sin\alpha,\cos\alpha)$ and $(\cos\alpha,-\sin\alpha)$ for a fixed real $\alpha$. Let $U:L^2((a,b),r\,dx)\to L^2(\mathbb R,\mu)$ be the unitary spectral transform with forward kernel $s(\lambda,x)$. For every $z\in\mathbb C\setminus\mathbb R$,

$$
\frac{\operatorname{Im}m_b(z)}{\operatorname{Im}z}
=\int_a^b |u_b(z,x)|^2r(x)\,dx
=\int_{\mathbb R}\frac{d\mu(\lambda)}{|\lambda-z|^2}.
$$

## Depends on

- [Regular left basis and normalized right solution](regular-left-basis-and-normalized-right-solution.md)
- [The space $L^p$ of a measure](../../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Spectrum and resolvent set of a self-adjoint operator](../../../spectrum-of-self-adjoint-operators/the-spectrum-from-projections-of-open-intervals.md)
- [Imaginary part of the Weyl coefficient as a spatial norm](weyl-imaginary-part-as-a-spatial-norm.md)
- [Spectral coordinate of the right Weyl solution](spectral-coordinate-of-the-right-weyl-solution.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS GSM 157 (2014), §2.4, Theorem 2.19, pp. 86–87 (real spectrum); §9.3, (9.44)–(9.47), p. 234 (normalization and unitary transform), (9.54) and Lemma 9.14, (9.56), pp. 235–236 (spatial identity), Corollary 9.16, (9.60) and the following identity (9.61), p. 236 (spectral integral).
