# Weighted $L^2$ realization of $H^s(\mathbb R^n)$

For $s\ge 0$, take those complex $L^2(\mathbb R^n)$ functions $u$ for which $\xi\mapsto |\xi|^s\widehat u(\xi)$ is also in $L^2$. This is $H^s(\mathbb R^n)$. The Fourier transform here is the $L^2$ extension with kernel $(2\pi)^{-n/2}e^{-ix\cdot\xi}$.

The inner product

$$
\langle u,v\rangle_{H^s}=\int_{\mathbb R^n}\overline{\widehat u(\xi)}\,\widehat v(\xi)\,(1+|\xi|^2)^s\,d\xi
$$

makes $H^s(\mathbb R^n)$ a Hilbert space. In this inner product the map $u\mapsto\widehat u$ is unitary onto $L^2(\mathbb R^n,(1+|\xi|^2)^s\,d\xi)$.

## Depends on

- [The Fourier Sobolev space $H^s(\mathbb R^n)$](sobolev-space-of-real-order.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Unitary Equiv](../../operator-algebras/hilbert-c-star-modules/unitary/unitary-equiv.md)

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [$L^p$ is complete for $1 \le p \le \infty$](../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)

## Expansion

Attach surjectivity of the $L^2$ Fourier transform and its agreement, on $L^2$ inputs, with the transform obtained by duality on Schwartz functions (Teschl, Theorem 7.5, p. 190; Hunter–Nachtergaele, §§11.6, 11.8, pp. 306, 311–312).

- Prove that the Fourier transform $\mathcal F f(\xi) = (2\pi)^{-n/2}\int_{\mathbb R^n} e^{-ix\cdot\xi}f(x)\,dx$ on $\mathcal S(\mathbb R^n)$ extends to a unitary operator $\mathcal F : L^2(\mathbb R^n) \to L^2(\mathbb R^n)$; in particular the extension is onto (Teschl, 2014, §7.1, Theorem 7.5 and its proof, p. 190).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, Graduate Studies in Mathematics 157, §7.2, (7.19)–(7.20), p. 194 and first paragraph of p. 195; §7.1, (7.3), p. 187 and Theorem 7.5, p. 190.
- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf), World Scientific, 2001, §11.6, Definition 11.30, p. 306, and §11.8, Theorem 11.37 and the preceding construction, pp. 311–312.
