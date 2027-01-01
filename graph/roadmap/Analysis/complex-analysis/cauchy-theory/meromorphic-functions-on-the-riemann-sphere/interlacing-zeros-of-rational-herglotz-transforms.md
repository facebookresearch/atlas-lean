# Interlacing zeros of rational Herglotz transforms vanishing at infinity

Let $F$ be a rational function, written as a quotient of complex polynomials with no common factor; its zeros and poles are those of this reduced quotient. Suppose $F(\bar z)=\overline{F(z)}$ wherever both sides are defined. Suppose also that it is holomorphic on $\mathbb C_+=\{z:\operatorname{Im}z>0\}$, satisfies $\operatorname{Im}F(z)\ge0$ there, and obeys $\lim_{|z|\to\infty}|zF(z)|=M<\infty$. For $M=0$ the only solution is $F\equiv0$. For $M>0$ the solutions are exactly

$$F(z)=\sum_{j=1}^{N}\frac{c_j}{t_j-z},\qquad N\ge1,\quad t_1<\cdots<t_N\text{ real},\quad c_j>0,\quad \sum_{j=1}^{N}c_j=M.$$

For every nonzero solution, each pole is simple. There is one simple zero in each open gap $(t_j,t_{j+1})$ and no other finite zeros. In the coordinate $w=1/z$ the function also has a simple zero at infinity. In particular the one-pole case has no finite zero. These multiplicity statements do not apply to the identically zero function.

## Depends on

- [Rational Functions](../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/holonomic-d-modules-and-regular-riemann-hilbert/regular-singular-connections/rational-functions.md)
- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md)
- [Closed upper half-plane](../../geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/closed-upper-half-plane.md)
- [Meromorphic Order At eval div](meromorphic-order-at-eval-div.md)
- [Meromorphic Order At eval div comp inv](meromorphic-order-at-eval-div-comp-inv.md)
- [Herglotz functions with the closed upper half-plane as target](herglotz-functions-with-closed-target.md)

## Proof depends on

- [Laurent expansion on an annulus](../isolated-singularities-laurent-series-and-residues/laurent-expansion.md)
- [An entire function of sublinear growth is constant](../../entire-functions/liouville-type-theorems/exists-const-of-differentiable-of-tendst.md)
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Real poles under a local half-plane condition](real-poles-under-a-local-half-plane-condition.md)
- [Imaginary part of a positive point mass transform](imaginary-part-of-a-positive-point-mass-transform.md)
- [Riemann’s removable singularity theorem](../isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md) on small punctured discs after subtracting the pole terms.
- [Interlacing for a Herglotz series with locally finite real poles](../../entire-functions/mittag-leffler-theorem/interlacing-for-locally-finite-herglotz-poles.md) for a finite set of masses.
- The poles of a reduced rational function are the roots of its denominator. At a simple pole its modulus tends to infinity, and the same divergence holds at poles of higher order.

## Expansion

Compare the two target conventions against the source. Use conjugation to exclude nonreal poles, then subtract the real principal parts and apply the growth condition to the entire remainder. In the interlacing formula take $b=0$ and $a=\sum_j c_j t_j/(1+t_j^2)$ to cancel the subtractions. Check the order at infinity in the coordinate $w=1/z$, separating the empty sum first.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=140), AMS Graduate Studies in Mathematics 157 (2014), §3.4: p. 119, for the convention that the domain is the open upper half-plane and the target is its closure; and Problem 3.26, printed p. 128, for the setting: rational functions with $F(z^*)=F(z)^*$ and $\lim_{|z|\to\infty}|zF(z)|=M<\infty$. Problem 3.28, p. 128, supplies the simplicity of the real poles and zeros and their interlacing for the discrete representing measure.

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., Problem 3.27, printed p. 128, for strict positivity of the imaginary part of a nonzero solution in the upper half-plane (not read; unverified).
- O. Holtz and M. Tyaglov, *Structured matrices, continued fractions, and root localization of polynomials*, SIAM Review **54** (2012), no. 3, 421–509, DOI: 10.1137/090781127. Locators follow arXiv:0912.4703v3, §3.1, pp. 45–46: Lemma 3.3 and Theorem 3.4, equivalences 1), 2) and 6). Applied to $-F$ with the stated decay, these give the partial-fraction classification and its converse, as well as the simplicity and interlacing of the finite zeros and poles.

The total mass $M=\sum_j c_j$, the zero-mass case, the simple zero at infinity for a nonzero solution, and the one-pole case follow directly from this form.
