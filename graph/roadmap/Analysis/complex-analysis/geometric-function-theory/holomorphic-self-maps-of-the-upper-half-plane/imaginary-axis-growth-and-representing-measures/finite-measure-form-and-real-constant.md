# Removing the compensator for a finite representing measure

Suppose $(a,0,\mu)$ represent $F$ and $\mu(\mathbb R)<\infty$. Write

$$
\widetilde a=a-\int_{\mathbb R}\frac{\lambda}{1+\lambda^2}\,d\mu(\lambda).
$$

Then $\widetilde a$ is real and for $z\in\mathbb C_+$,

$$
F(z)=\widetilde a+\int_{\mathbb R}\frac{1}{\lambda-z}\,d\mu(\lambda).
$$

## Depends on

- [Real-line representing data of a Herglotz–Nevanlinna function](representing-data-on-the-real-line.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): linearity on integrable functions permits splitting off the real compensator.

## Proof depends on

- [Integrability of bounded test functions](../../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/integrable-of-bounded.md): $\lambda/(1+\lambda^2)$ is bounded and continuous, and the representing measure here has finite total mass.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=134), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, p. 122, Corollary 3.21, (3.98)–(3.99); §3.2, p. 112, (3.62) for the transform convention.

## Related topics

- [Stieltjes transform of a probability measure](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)
