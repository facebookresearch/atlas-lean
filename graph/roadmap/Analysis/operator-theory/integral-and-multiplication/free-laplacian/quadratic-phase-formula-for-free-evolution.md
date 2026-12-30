# Quadratic-phase formula for free evolution

Let $H_0=-\Delta$ on $H^2(\mathbb R^n)\subset L^2(\mathbb R^n)$, $n\ge1$. For $u\in L^2(\mathbb R^n)$ and real $t$, the unitary angular-frequency Fourier transform gives

$$
\widehat{e^{-itH_0}u}(\xi)=e^{-it|\xi|^2}\widehat u(\xi).
$$

For $t\ne0$ put $q_t(x)=\exp(i|x|^2/(4t))$. The same evolution factors as

$$
(e^{-itH_0}u)(x)=(2it)^{-n/2}q_t(x)\,\widehat{q_t u}\!\left(\frac{x}{2t}\right).
$$

The power uses the principal argument of $it$. For $u\in L^1\cap L^2$, the equivalent kernel formula is an ordinary integral,

$$
(e^{-itH_0}u)(x)=(4\pi it)^{-n/2}\int_{\mathbb R^n}q_t(x-y)u(y)\,dy.
$$

For general $L^2$ input the kernel integral is interpreted by an $L^2$ limit.

## Depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Self-adjointness of the free Laplacian](self-adjointness-of-the-free-laplacian.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)

## Proof depends on

- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](../../../harmonic-analysis/dispersive-equations-and-bourgain-spaces/free-schrodinger-propagator-dispersive-decay.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Bounded pointwise convergence for spectral integrals](bounded-pointwise-convergence-for-spectral-calculus.md)
- [Convolution kernel of a square-integrable Fourier symbol](kernel-of-a-square-integrable-fourier-multiplier.md)

## Expansion

- Prove that for real $t$, $\varepsilon > 0$, and $f_\varepsilon(\lambda) = e^{-it\lambda - \varepsilon|\lambda|}$ on $\mathbb R$ (so that $|f_\varepsilon| \le 1$, $f_\varepsilon(\lambda) = e^{-(it + \varepsilon)\lambda}$ for $\lambda \ge 0$, and $f_\varepsilon(\lambda) \to e^{-it\lambda}$ for every $\lambda$), $f_{\varepsilon_k}(H_0)\psi \to e^{-itH_0}\psi$ for every $\psi \in L^2(\mathbb R^n)$ and every sequence $\varepsilon_k \downarrow 0$, by [bounded pointwise convergence for spectral integrals](bounded-pointwise-convergence-for-spectral-calculus.md) (Teschl, 2014, Section 7.4, Equation (7.39), p. 199).
- Prove that for every $u \in L^1(\mathbb R^n) \cap L^2(\mathbb R^n)$, $t \in \mathbb R$, and $\varepsilon > 0$, $(f_\varepsilon(H_0)u)(x) = (4\pi(it + \varepsilon))^{-n/2} \int_{\mathbb R^n} \exp\bigl(-|x - y|^2 / (4(it + \varepsilon))\bigr) u(y)\, dy$, the power taken with the principal argument of $it + \varepsilon$, from the [Fourier transform of a Gaussian](../../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md) and the [convolution kernel of a square-integrable Fourier symbol](kernel-of-a-square-integrable-fourier-multiplier.md) (Teschl, 2014, Section 7.4, Equation (7.40), p. 199).
- Prove that for $t \ne 0$ and $u \in L^1(\mathbb R^n) \cap L^2(\mathbb R^n)$, the Gaussian-regularized integral in $(f_\varepsilon(H_0)u)(x)$ converges pointwise as $\varepsilon \downarrow 0$ to $(4\pi it)^{-n/2} \int_{\mathbb R^n} q_t(x - y) u(y)\, dy$, by [dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md) (Teschl, 2014, Section 7.4, Equation (7.41), pp. 199–200).
- Prove that for $t \ne 0$ and $u \in L^1(\mathbb R^n) \cap L^2(\mathbb R^n)$, $(4\pi it)^{-n/2} \int_{\mathbb R^n} q_t(x - y) u(y)\, dy = (2it)^{-n/2} q_t(x)\, \widehat{q_t u}(x / (2t))$ (Teschl, 2014, Section 7.4, Equation (7.43), p. 200).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §7.4, (7.38)–(7.41) and the limiting interpretation, pp. 199–200, and (7.43), p. 200; §7.1, Lemma 7.3, pp. 188–189 (choice of square root).
