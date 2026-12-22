# Weighted tail test on the imaginary axis

Let $(a,b,\mu)$ represent $F$ and assume $b=0$. For every real $\gamma$ strictly between $0$ and $2$,

$$
\int_{\mathbb R}\frac{d\mu(\lambda)}{1+|\lambda|^\gamma}<\infty
\quad\Longleftrightarrow\quad
\int_1^\infty\frac{\operatorname{Im}F(iy)}{y^\gamma}\,dy<\infty.
$$

Both integrals are nonnegative Lebesgue integrals with values in $[0,\infty]$; the total mass $\mu(\mathbb R)$ need not be finite.

## Depends on

- [Real-line representing data of a Herglotz–Nevanlinna function](representing-data-on-the-real-line.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md): either side of the test can be infinite.
- [Real power of a real number](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): the exponent $\gamma$ is real and the bases are nonnegative.
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Imaginary-axis mass identity](imaginary-axis-mass-identity.md)
- [Imaginary-part bound and finite representing mass](imaginary-part-bound-and-finite-mass.md)
- [σ-finite measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md): the weighted mass condition gives finite mass on each bounded interval, so the real line has a countable cover of finite mass.
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

- Prove that the restriction of $\mu$ to $[-1,1]$ contributes finitely to both sides of the equivalence: its mass is finite, and its part of $\operatorname{Im}F(iy)=\int_{\mathbb R}y(\lambda^2+y^2)^{-1}\,d\mu(\lambda)$ is at most $\mu([-1,1])/y$ (Teschl, 2014, proof of Lemma 3.30, p. 127).
- Prove that if $\mu([-1,1])=0$, then $\int_0^1 y^{-\gamma}\operatorname{Im}F(iy)\,dy<\infty$ (not covered in Teschl, 2014, proof of Lemma 3.30, p. 127).
- Prove that $\int_0^\infty y^{1-\gamma}(\lambda^2+y^2)^{-1}\,dy=\dfrac{\pi/2}{|\lambda|^\gamma\sin(\gamma\pi/2)}$ for every real $\lambda\ne0$ and every $\gamma$ with $0<\gamma<2$ (used without proof in Teschl, 2014, proof of Lemma 3.30, p. 127).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=139), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, p. 127, Lemma 3.30, (3.113) and its proof.
