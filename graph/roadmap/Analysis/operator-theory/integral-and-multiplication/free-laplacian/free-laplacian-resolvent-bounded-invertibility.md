# Bounded invertibility of the shifted free Laplacian

Let $H_0 = -\Delta$ on $H^2(\mathbb R^n) \subset L^2(\mathbb R^n)$, $n \ge 1$. For every $z \in \mathbb C \setminus [0, \infty)$, the operator $H_0 - zI$ is bijective from $H^2(\mathbb R^n)$ onto [$L^2(\mathbb R^n)$](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), and its inverse $R_0(z) = (H_0 - zI)^{-1}$ is a [bounded linear operator](../../bounded-operators/bounded-linear-operator.md) on $L^2(\mathbb R^n)$ satisfying $\widehat{R_0(z)u}(\xi) = (|\xi|^2 - z)^{-1} \widehat u(\xi)$ and $\|R_0(z)\| \le (\operatorname{dist}(z, [0, \infty)))^{-1}$.

## Depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Self-adjointness of the free Laplacian](self-adjointness-of-the-free-laplacian.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/bounded-linear-operator.md)

## Proof depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)

## Expansion

- Prove that for every $z \in \mathbb C \setminus [0, \infty)$ and every $\xi \in \mathbb R^n$, $|(|\xi|^2 - z)^{-1}| \le (\operatorname{dist}(z, [0, \infty)))^{-1}$ (Teschl, 2014, Section 7.3, Equation (7.32) and Theorem 7.17, p. 198).
- Prove that multiplication by $(|\xi|^2 - z)^{-1}$ maps $L^2(\mathbb R^n)$ bijectively onto $\{v \in L^2(\mathbb R^n) : |\xi|^2 v(\xi) \in L^2(\mathbb R^n)\}$ as the two-sided inverse of multiplication by $|\xi|^2 - z$ (Teschl, 2014, Section 7.3, Equation (7.32), p. 198).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, Section 7.3, Equation (7.32) and Theorem 7.17, p. 198, and Section 2.4, Equations (2.69)–(2.71), p. 83.
