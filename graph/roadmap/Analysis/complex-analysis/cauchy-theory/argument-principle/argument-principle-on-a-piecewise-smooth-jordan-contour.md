# Argument principle on a piecewise-smooth Jordan contour

Let $\Gamma$ be a piecewise continuously differentiable Jordan curve in $\mathbb{C}$, positively oriented, and let $D$ be the bounded component of $\mathbb{C} \setminus \Gamma$. Let $f$ be meromorphic on an open set containing $D \cup \Gamma$, with no zeros or poles on $\Gamma$. Let $Z$ and $P$ be the numbers of zeros and poles of $f$ in $D$, counted with multiplicity. Then

$$\frac{1}{2\pi i}\oint_\Gamma \frac{f'(z)}{f(z)}\, dz = Z - P,$$

and this number is the winding number about $0$ of the closed curve $f \circ \Gamma$, that is, $\frac{1}{2\pi}$ times the net change of a continuous argument of $f$ along $\Gamma$. Traversing $\Gamma$ clockwise changes the sign. The Nyquist contour, an interval of the imaginary axis with small semicircular indentations closed by a large half-circle, is such a curve.

## Expansion

The proof combines Cauchy's theorem on the Jordan domain $D$ with the residue of $f'/f$ at a zero or pole of order $m$, which is $m$ or $-m$. Beyond the [argument principle on a closed disc](argument-principle-closed-ball-general.md), the general Jordan-domain version needs the Jordan curve theorem for piecewise-smooth curves and Cauchy's theorem for their interiors, or, for the Nyquist contour in particular, a decomposition of the half-disc with indentations into finitely many convex pieces.

- Prove that a positively oriented piecewise continuously differentiable Jordan curve winds once around every point of its bounded complementary component (not covered in Åström and Murray, 2021, §10.2).
- Prove that $\frac{1}{2\pi i}\oint_\Gamma\frac{f'(z)}{f(z)}\,dz=Z-P$ ([Argument principle for a simple closed curve](argument-principle.md)).
- Prove that if $a$ is a zero of order $m$ of $f$, respectively a pole of order $m$, then $f'/f$ has a simple pole at $a$ with residue $m$, respectively $-m$ (Åström and Murray, 2021, §10.2, proof of Theorem 10.3, p. 10-13).
- Prove that for a closed piecewise continuously differentiable curve $\Gamma$ avoiding the zeros and poles of $f$ and a continuous logarithm $L$ of $f\circ\Gamma$ along it, $\oint_\Gamma f'(z)/f(z)\,dz$ equals the change of $L$ along $\Gamma$ (Åström and Murray, 2021, §10.2, proof of Theorem 10.3, p. 10-13).
- Prove that the real part of that change, the change of $\log\lvert f\rvert$ along $\Gamma$, is $0$ (Åström and Murray, 2021, §10.2, proof of Theorem 10.3, p. 10-13).

## Depends on

- [Argument principle on a closed disc](argument-principle-closed-ball-general.md): the disc case, which this statement extends to piecewise-smooth Jordan contours

## Proof depends on

- [Argument principle for a simple closed curve](argument-principle.md): supplies the equality of the logarithmic-derivative integral with the zero and pole count; the remaining step identifies that integral with the winding number about $0$ of $f \circ \Gamma$

## Sources

- K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and Engineers*, 2nd ed., Princeton University Press, 2021 (electronic edition v3.0i, <https://www.cds.caltech.edu/~murray/books/AM08/pdf/fbs-public_03Oct18.pdf>), Section 10.2, Theorem 10.3 (principle of variation of the argument: for a closed bounded region $D$ with boundary $\Gamma$ and $f$ analytic in $D$ and on $\Gamma$ except at finitely many poles and zeros, the winding number is $\frac{1}{2\pi}\Delta\arg_\Gamma f = \frac{1}{2\pi i}\oint_\Gamma f'/f = Z - P$, p. 10-12).
- Read in the electronic edition linked above (SHA-256 6abbab957894e320b27272e8eb7e3007946e77fc3fc747167a6cce5ce4fdf841); step locators follow its printed chapter-page numbers.
