# Bounded invertibility of the shifted free Laplacian

Let $H_0 = -\Delta$ on $H^2(\mathbb R^n) \subset L^2(\mathbb R^n)$, $n \ge 1$. For every $z \in \mathbb C \setminus [0, \infty)$, the operator $H_0 - zI$ is bijective from $H^2(\mathbb R^n)$ onto [$L^2(\mathbb R^n)$](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), and its inverse $R_0(z) = (H_0 - zI)^{-1}$ is a [bounded linear operator](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) on $L^2(\mathbb R^n)$ satisfying $\widehat{R_0(z)u}(\xi) = (|\xi|^2 - z)^{-1} \widehat u(\xi)$ and $\|R_0(z)\| \le (\operatorname{dist}(z, [0, \infty)))^{-1}$.

## Depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Self-adjointness of the free Laplacian](self-adjointness-of-the-free-laplacian.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)

## Expansion

- Prove that for every $z \in \mathbb C \setminus [0, \infty)$ and every $\xi \in \mathbb R^n$, $|(|\xi|^2 - z)^{-1}| \le (\operatorname{dist}(z, [0, \infty)))^{-1}$, since $|\xi|^2 \in [0, \infty)$.
- Prove that multiplication by $|\xi|^2 - z$ on its maximal domain $\{v \in L^2(\mathbb R^n) : |\xi|^2 v \in L^2(\mathbb R^n)\}$ is a bijection onto $L^2(\mathbb R^n)$ inverted by multiplication by $(|\xi|^2 - z)^{-1}$, which is bounded, of norm $\sup_\xi |(|\xi|^2 - z)^{-1}|$ (stated without proof in Teschl, 2014, Section 2.4, Example (multiplication operator), Equations (2.74)–(2.75), pp. 83–84).
- Prove that $H_0 - zI = \mathcal F^{-1} (|\xi|^2 - z) \mathcal F$ on $H^2(\mathbb R^n)$, so that $R_0(z) = \mathcal F^{-1} (|\xi|^2 - z)^{-1} \mathcal F$ and $\|R_0(z)\| = \sup_\xi |(|\xi|^2 - z)^{-1}|$, by the [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md) and the [Plancherel identity](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md) (stated without proof in Teschl, 2014, Section 7.3, Equation (7.32), p. 198).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, Section 7.3, Equation (7.32), p. 198, and Section 2.4, Equations (2.69)–(2.71), p. 83, and the multiplication-operator example, Equations (2.74)–(2.75), pp. 83–84.
