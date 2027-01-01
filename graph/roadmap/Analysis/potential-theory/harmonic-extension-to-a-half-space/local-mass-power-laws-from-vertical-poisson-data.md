# A symmetric local mass law is equivalent to a vertical Poisson asymptotic

Let $\mu$ be a finite positive Borel measure on $\mathbb R$, $x\in\mathbb R$, and $F(z)=\int (t-z)^{-1}\,d\mu(t)$ for $\operatorname{Im}z>0$. For $0<\alpha<2$ put $k_\alpha=\pi\alpha/(2\sin(\pi\alpha/2))$. For each finite $C\ge0$,

$$
 \lim_{r\downarrow0}\frac{\mu([x-r,x+r])}{r^\alpha}=C
 \quad\Longleftrightarrow\quad
 \lim_{y\downarrow0}y^{1-\alpha}\operatorname{Im}F(x+iy)=k_\alpha C.
$$

Thus exact measurements along a single vertical line determine the coefficient of a *symmetric* local mass power law. No density near $x$ is assumed; these measurements do not distinguish how mass at distance $r$ is divided between the two sides of $x$.

## Depends on

- [Stieltjes inversion formula](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-perron-inversion-and-weak-convergence.md), for the transform of a finite positive measure.
- [Real power of a real number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [The imaginary part of the Borel transform of a finite measure on a vertical line is an average of its symmetric interval masses](vertical-poisson-heights-as-averages-of-symmetric-masses.md), for the layer-cake form of $y^{1-\alpha}\operatorname{Im}F(x+iy)$.
- [Finite-radius keyhole identity for Euler’s integral](../../special-functions/gamma-function/beta-integrals/finite-radius-keyhole-identity-for-eulers-integral.md), for Euler's integral.
- [The interval integral of the product rule](../../real-functions/integration/integration-of-the-derivative-of-a-product/the-interval-integral-of-the-product-rule.md), for integration by parts on finite intervals.
- [Change of variables in the Lebesgue integral on the line](../../real-functions/integration/change-of-variables-on-an-interval.md), for the substitutions in Euler's integral.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for the forward implication.
- [Finite positive measures on the unit interval with bounded masses converge against all continuous functions once they converge against every function $q\mapsto1/(1+hq)$ with $h>-1$](weak-convergence-on-the-unit-interval-from-fractional-test-functions.md), for the converse.

## Expansion

- Settle the two lemma pages linked under `## Proof depends on`, then formalize the statement.
- Check the setting and the case $\alpha=1$ against Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., §3.4, Theorem 3.26, printed pp. 125–126, and Appendix A.10, (A.72)–(A.73), printed p. 334.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=137), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.26 and its proof, printed pp. 125–126, for the setting: the Borel transform of a measure, read along a vertical line and compared with the masses of symmetric intervals. Theorem 3.26 and Appendix A.10, (A.72)–(A.73), printed p. 334, also give the forward implication at $\alpha=1$: a symmetric mass asymptotic $Cr$ gives the Poisson limit $\pi C/2$. The general exponent, its constant $k_\alpha$ and the converse are derived here.
