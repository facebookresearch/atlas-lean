# Sectorial asymptotics for finite representing mass

Let $F$ have representing data $(a,0,\mu)$ with finite total mass and put $\widetilde a=a-\int_{\mathbb R}\lambda(1+\lambda^2)^{-1}\,d\mu(\lambda)$. In the lower half-plane use the reflected extension $F(z)=\overline{F(\overline z)}$. As $|z|\to\infty$ within any closed angular sector lying strictly inside either half-plane,

$$
F(z)=\widetilde a-\frac{\mu(\mathbb R)}{z}+o(1/|z|).
$$

The remainder multiplied by $|z|$ tends to zero within the chosen sector.

## Depends on

- [Real-line representing data of a Herglotz–Nevanlinna function](representing-data-on-the-real-line.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Removing the compensator for a finite representing measure](finite-measure-form-and-real-constant.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

Attach the estimate $|\lambda/(\lambda-z)|\le |z|/|\operatorname{Im}z|$ that supplies a uniform dominator on a fixed sector in the proof of (3.100), §3.4, p. 123.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=134), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, pp. 122–123, Corollary 3.21, (3.99)–(3.100) and its dominated-convergence estimate; p. 119 for reflection.
