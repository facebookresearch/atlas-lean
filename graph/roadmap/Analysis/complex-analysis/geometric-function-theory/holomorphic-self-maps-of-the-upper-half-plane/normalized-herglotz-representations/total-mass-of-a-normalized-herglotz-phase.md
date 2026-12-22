# The total mass of a normalized Herglotz function and its boundary phase

Let $F$ be a holomorphic map from the open upper half-plane to itself. Write $C_\nu(z)=\int_{\mathbb R}(t-z)^{-1}\,d\nu(t)$ for the Cauchy transform of a finite positive measure. The following representations are equivalent:

- $F(z)=1+C_\mu(z)$ for a finite positive Borel measure $\mu$ on $\mathbb R$.
- $F(z)=\exp(C_{\xi\,dt}(z))$ for an integrable measurable function $\xi:\mathbb R\to[0,1]$.

In the second representation $\xi(t)=\lim_{y\downarrow0}\operatorname{Arg}F(t+iy)/\pi$ for Lebesgue-almost every $t$. The two total masses agree:

$$
\mu(\mathbb R)=\int_{\mathbb R}\xi(t)\,dt.
$$

## Depends on

- [Herglotz–Nevanlinna functions on the upper half-plane](../imaginary-axis-growth-and-representing-measures/herglotz-nevanlinna-functions.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Principal argument](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-argument.md)

## Proof depends on

- [Principal logarithm](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-logarithm.md)
- [Real-line representing data of a Herglotz–Nevanlinna function](../imaginary-axis-growth-and-representing-measures/representing-data-on-the-real-line.md)
- [Imaginary-axis mass identity](../imaginary-axis-growth-and-representing-measures/imaginary-axis-mass-identity.md)
- [Removing the compensator for a finite representing measure](../imaginary-axis-growth-and-representing-measures/finite-measure-form-and-real-constant.md)
- [Recovering the total mass on the imaginary axis](../imaginary-axis-growth-and-representing-measures/recovering-total-mass-on-the-imaginary-axis.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)

## Expansion

A good expansion links:

- The exponential representation of a Herglotz function by its boundary phase (Teschl, Problem 3.33, printed p. 129).
- The Stieltjes inversion formula for a Herglotz function on a bounded open interval, with half the atoms at the endpoints.
- The almost-everywhere boundary limit of the Poisson integral of an integrable function on the real line, at its Lebesgue points.
- [Lebesgue differentiation theorem for doubling measures](../../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md)
- [Outer regularity of Lebesgue measure](../../../../../MeasureTheory/measures/regular-measures/outer-regularity-of-lebesgue-measure/README.md)
- The Radon–Nikodym theorem for a σ-finite positive measure absolutely continuous with respect to Lebesgue measure.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=141), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4: Theorem 3.20, (3.94)–(3.96), printed pp. 121–122, for the representing measure of a Herglotz function and the kernel $(t-z)^{-1}$; Problem 3.33, printed p. 129, for the boundary phase $\operatorname{Arg}F/\pi$.

The main result is derived here.
