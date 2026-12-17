# Verified inclusions for linear systems and matrix nonsingularity

An approximate inverse $R$ turns nonsingularity of a matrix and enclosure of the solution of a linear system into inequalities that a computer can check rigorously: a norm or spectral-radius bound on $I - RA$, a directed-rounding bound in floating-point arithmetic, or an interval inclusion $\mathbf{Y} \subseteq \operatorname{int} \mathbf{X}$.

**Notation.** Fix $n \ge 1$ and write $I$ for the $n \times n$ identity matrix. An interval vector is a box $\mathbf{X} = [\underline{x}, \overline{x}] = \{x \in \mathbb{R}^n : \underline{x} \le x \le \overline{x}\}$ with $\underline{x} \le \overline{x}$ (inequalities between vectors and matrices are entrywise); $\mathbb{IR}^n$ is the set of interval vectors and $\mathbb{IR}^{n \times n}$ the set of interval matrices, defined in the same way. Sums and products in which an interval quantity occurs are evaluated with the [interval arithmetic operations](../../numerical-analysis/interval-arithmetic/interval-arithmetic-operations.md), entry by entry, with real numbers read as degenerate intervals; when an expression is evaluated, any order of the operations is allowed. By the inclusion property, $A \in \mathbf{A}$ and $x \in \mathbf{X}$ give $Ax \in \mathbf{A}\mathbf{X}$. The interior of a box is $\operatorname{int} \mathbf{X}$, and $\varrho(C)$ is the spectral radius of a square matrix $C$.

**(a) Spectral radius from an interval inclusion (Rump, Lemma 10.5).** Let $\mathbf{Z}, \mathbf{X} \in \mathbb{IR}^n$ and $\mathbf{C} \in \mathbb{IR}^{n \times n}$ satisfy $\mathbf{Z} + \mathbf{C}\mathbf{X} \subseteq \operatorname{int} \mathbf{X}$. Then $\varrho(C) < 1$ for every real matrix $C \in \mathbf{C}$.

**(b) Approximate-inverse criteria (Rump, Theorem 1.1, and Theorem 10.2 with (10.9)).** Let $A, R \in \mathbb{R}^{n \times n}$. If $\varrho(I - RA) < 1$, then $A$ is nonsingular (by [Invertibility of 1 − K when the spectral radius is below one](../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-unit-one-sub-of-spectral-radius-lt-on.md) applied to $K = I - RA$, since $RA = I - K$). If $\|I - RA\| < 1$ for the operator norm of a vector norm $\|\cdot\|$ on $\mathbb{R}^n$, then $A$ is nonsingular and, for all $b, \tilde{x} \in \mathbb{R}^n$,

$$
\|A^{-1} b - \tilde{x}\| \le \frac{\|R(b - A\tilde{x})\|}{1 - \|I - RA\|}.
$$

**(c) A floating-point certificate of nonsingularity (Rump, Algorithm 4.1 and Theorem 4.2).** Let $\mathbb{F}$ be the set of IEEE 754 floating-point numbers together with $\pm\infty$, with the [directed roundings](../../numerical-analysis/floating-point-interval-arithmetic-with-directed-rounding-is.md) $\mathrm{fl}_{\downarrow}(t) = \max\{f \in \mathbb{F} : f \le t\}$ and $\mathrm{fl}_{\uparrow}(t) = \min\{f \in \mathbb{F} : t \le f\}$ applied after each operation. For $A, R \in \mathbb{F}^{n \times n}$ with all entries finite, let $C_1$ be the matrix $RA - I$ evaluated with every operation rounded by $\mathrm{fl}_{\downarrow}$, let $C_2$ be the same expression evaluated with every operation rounded by $\mathrm{fl}_{\uparrow}$ (sums in any order), let $C = \max(|C_1|, |C_2|)$ entrywise, and let $c \in \mathbb{F}$ be the maximum row sum of $C$ evaluated with every operation rounded by $\mathrm{fl}_{\uparrow}$. Then $C_1 \le RA - I \le C_2$ entrywise and $\|RA - I\|_\infty \le c$; consequently, if $c < 1$, both $A$ and $R$ are nonsingular.

**(d) Interval inclusion of $A^{-1}b$ (Rump, Theorem 10.6).** Let $A, R \in \mathbb{R}^{n \times n}$, $b \in \mathbb{R}^n$ and $\mathbf{X} \in \mathbb{IR}^n$ satisfy

$$
Rb + (I - RA)\mathbf{X} \subseteq \operatorname{int} \mathbf{X}.
$$

Then $A$ and $R$ are nonsingular and $A^{-1} b \in Rb + (I - RA)\mathbf{X}$.

**(e) Residual form for interval data (Rump, (10.14), Algorithm 10.7 and Theorem 10.8).** Let $\mathbf{A} \in \mathbb{IR}^{n \times n}$, $\mathbf{b} \in \mathbb{IR}^n$, $R \in \mathbb{R}^{n \times n}$, $\tilde{x} \in \mathbb{R}^n$ and $\mathbf{X} \in \mathbb{IR}^n$, and suppose that the interval vector

$$
\mathbf{Y} := R(\mathbf{b} - \mathbf{A}\tilde{x}) + (I - R\mathbf{A})\mathbf{X}
$$

satisfies $\mathbf{Y} \subseteq \operatorname{int} \mathbf{X}$. Then every $A \in \mathbf{A}$ is nonsingular and the solution set $\Sigma(\mathbf{A}, \mathbf{b}) := \{x \in \mathbb{R}^n : Ax = b \text{ for some } A \in \mathbf{A},\ b \in \mathbf{b}\}$ is contained in $\tilde{x} + \mathbf{Y}$. The same conclusion holds when $\mathbf{Y}$ is evaluated with floating-point interval operations whose lower and upper endpoints are rounded outward by $\mathrm{fl}_{\downarrow}$ and $\mathrm{fl}_{\uparrow}$, because each such operation returns a box containing the exact interval result.

## Depends on

- [Interval](../../numerical-analysis/interval-arithmetic/interval.md)
- [Interval arithmetic operations](../../numerical-analysis/interval-arithmetic/interval-arithmetic-operations.md)
- [Floating-point interval arithmetic with directed rounding is sound](../../numerical-analysis/floating-point-interval-arithmetic-with-directed-rounding-is.md)

## Proof depends on

- [Invertibility of 1 − K when the spectral radius is below one](../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-unit-one-sub-of-spectral-radius-lt-on.md)

- [Powers of a matrix tend to zero exactly when its spectral radius is less than one](../../numerical-analysis/stationary-iterative-methods/matrix-powers-tend-to-zero.md)
- [Monotonicity of the spectral radius on nonnegative matrices](../../numerical-analysis/stationary-iterative-methods/regular-splittings-and-m-matrices/spectral-radius-is-monotone-on-nonnegative-matrices.md)
- [Interval evaluation encloses the range](../../numerical-analysis/interval-arithmetic/interval-evaluation-encloses-the-range.md)

## Sources

- S. M. Rump, *Verification methods: Rigorous results using floating-point arithmetic*, Acta Numerica 19 (2010), 287–449, Section 1.6, Theorem 1.1; Section 4, (4.1)–(4.3), Algorithm 4.1 and Theorem 4.2; Sections 5.3 and 5.5, (5.14)–(5.17); Section 9, (9.1)–(9.3); Section 10.3, (10.8), Theorem 10.2 and its bound (10.9); Section 10.5, Lemma 10.5, Theorem 10.6, (10.14), Algorithm 10.7 and Theorem 10.8, [DOI:10.1017/S096249291000005X](https://doi.org/10.1017/S096249291000005X). Section, theorem and equation numbers follow the author's corrected copy of the article, in which Lemma 10.5 is on p. 56.
