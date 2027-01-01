# A positive Lyapunov exponent is undecidable in the quadratic family

For $a \in (0,2]$, let $Q_a(x) = 1-a x^2$ on $\mathbb R$. Write $Q_a^n$ for the $n$th iterate and $D$ for the derivative. The exponent at the critical value $1$ and its positive parameter set are

$$
\lambda(Q_a) = \limsup_{n \to \infty} \frac{1}{n}\log |D Q_a^n(1)|,
\qquad
\exp^+(Q) = \{a \in (0,2] : \lambda(Q_a) > 0\},
$$

with $\log 0 = -\infty$.

**Theorem A (quadratic Lyapunov clause).** The set $\exp^+(Q)$ is undecidable over $\mathbb R$: it and its complement in $\mathbb R$ cannot both be halting sets of Blum–Shub–Smale machines with real constants.

## Depends on

- [Blum-Shub-Smale machines and their halting problems](../../../TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md)
- [Halting domain of a Blum–Shub–Smale machine](../../../TheoryOfComputation/computability/blum-shub-smale-machine-execution/halting-domain.md)

## Proof depends on

- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Attracting periodic points of real maps](attracting-periodic-point.md)
- [Real Blum–Shub–Smale halting sets have at most countably many connected components](components-of-real-halting-sets.md)

## Expansion

- Existence of a subset of $\exp^+(Q)$ of positive Lebesgue measure (Benedicks and Carleson).
- Exclusion of attracting cycles for $a \in \exp^+(Q)$.
- Openness and density in $(0,2]$ of the parameters with an attracting cycle (Graczyk–Świątek and Lyubich).
- Every subset of the real line with empty interior that contains a set of positive Lebesgue measure has uncountably many connected components.

## Sources

- A. Arbieto and C. Matheus, "Decidability of chaos for some families of dynamical systems", Foundations of Computational Mathematics 4 (2004), no. 3, https://doi.org/10.1007/s10208-003-0085-y; read in arXiv:math/0212101v2 (Theorem A in the introduction, the definitions and Proposition 2.5 in Section 2, and the proof of Theorem A in Section 3 of arXiv:math/0212101v2).
