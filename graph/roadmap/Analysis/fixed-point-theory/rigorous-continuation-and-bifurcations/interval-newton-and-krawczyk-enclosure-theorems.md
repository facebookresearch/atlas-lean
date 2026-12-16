# Interval Newton and Krawczyk enclosure theorems

For a continuously differentiable map $f$ from an open set $D \subseteq \mathbb{R}^n$ to $\mathbb{R}^n$, an interval enclosure of the Jacobian over a box turns the mean value theorem into a set inclusion; the interval Newton operator and Krawczyk's operator then certify, by a single inclusion of boxes, that the box holds exactly one zero of $f$.

**Notation.** Interval vectors $\mathbf{X} \in \mathbb{IR}^n$ (boxes), interval matrices, their arithmetic and the interior $\operatorname{int} \mathbf{X}$ are as on [Verified inclusions for linear systems and matrix nonsingularity](verified-inclusions-for-linear-systems.md). For a nonempty bounded set $S \subseteq \mathbb{R}^n$ (or $S \subseteq \mathbb{R}^{n \times n}$), $\operatorname{hull}(S)$ is the smallest box containing $S$, the intersection of all boxes containing it. For a box $\mathbf{X}$ on a neighbourhood of which $f$ is continuously differentiable, with [Jacobian matrix](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md) $f'(x)$ at $x$, write

$$
J_f(\mathbf{X}) := \operatorname{hull}\{f'(x) : x \in \mathbf{X}\} \in \mathbb{IR}^{n \times n}
$$

for the interval hull of the Jacobian matrices of $f$ over $\mathbf{X}$.

**(a) Interval mean value theorem (Rump, Theorem 13.1).** Let $f$ be continuously differentiable on an open set containing the box $\mathbf{X} := \operatorname{hull}(\{x, \tilde{x}\})$. Then $f(x) \in f(\tilde{x}) + J_f(\mathbf{X})(x - \tilde{x})$; more precisely, $f(x) - f(\tilde{x}) = M(x - \tilde{x})$ for some real matrix $M \in J_f(\mathbf{X})$.

**(b) Interval Newton operator (Rump, Theorem 13.2).** Let $\mathbf{X} \in \mathbb{IR}^n$, let $f$ be continuously differentiable on an open set containing $\mathbf{X}$, suppose every real matrix $M \in J_f(\mathbf{X})$ is nonsingular, and for $\tilde{x} \in \mathbf{X}$ put

$$
N(\tilde{x}, \mathbf{X}) := \{\tilde{x} - M^{-1} f(\tilde{x}) : M \in J_f(\mathbf{X})\}.
$$

If $N(\tilde{x}, \mathbf{X}) \subseteq \mathbf{X}$, then $f$ has exactly one zero $\hat{x}$ in $\mathbf{X}$. If $N(\tilde{x}, \mathbf{X}) \cap \mathbf{X} = \emptyset$, then $f$ has no zero in $\mathbf{X}$. In every case, each zero of $f$ in $\mathbf{X}$ lies in $N(\tilde{x}, \mathbf{X})$.

**(c) Krawczyk operator (Rump, Theorem 13.3).** Let $D \subseteq \mathbb{R}^n$ be open and $f : D \to \mathbb{R}^n$ continuously differentiable, and let $\tilde{x} \in \mathbb{R}^n$, $R \in \mathbb{R}^{n \times n}$ and $\mathbf{X} \in \mathbb{IR}^n$ satisfy $0 \in \mathbf{X}$ and $\tilde{x} + \mathbf{X} \subseteq D$. Define the Krawczyk operator, evaluated in interval arithmetic, by

$$
S(\mathbf{X}, \tilde{x}) := -R f(\tilde{x}) + \bigl(I - R\, J_f(\tilde{x} + \mathbf{X})\bigr)\mathbf{X}.
$$

If $S(\mathbf{X}, \tilde{x}) \subseteq \operatorname{int} \mathbf{X}$, then $R$ and every real matrix $M \in J_f(\tilde{x} + \mathbf{X})$ are nonsingular, $f$ is injective on $\tilde{x} + \mathbf{X}$, and $f$ has a zero $\hat{x} \in \tilde{x} + S(\mathbf{X}, \tilde{x})$, which is the only zero of $f$ in $\tilde{x} + \mathbf{X}$.

Unlike (b), the hypothesis of (c) involves only a real preconditioner $R$, usually an approximate inverse of $f'(\tilde{x})$, and no inverse of an interval matrix.

## Depends on

- [Interval](../../numerical-analysis/interval-arithmetic/interval.md)
- [Interval arithmetic operations](../../numerical-analysis/interval-arithmetic/interval-arithmetic-operations.md)
- [Jacobian matrix](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Verified inclusions for linear systems and matrix nonsingularity](verified-inclusions-for-linear-systems.md)

## Proof depends on

- [Brouwer's fixed-point theorem for the standard simplex](../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point.md)
- [Verified inclusions for linear systems and matrix nonsingularity](verified-inclusions-for-linear-systems.md)
- [Interval evaluation encloses the range](../../numerical-analysis/interval-arithmetic/interval-evaluation-encloses-the-range.md)

## Sources

- S. M. Rump, *Verification methods: Rigorous results using floating-point arithmetic*, Acta Numerica 19 (2010), 287–449, Section 13, (13.1)–(13.9), Theorems 13.1, 13.2 and 13.3, with Lemma 10.5 used in the proof of Theorem 13.3, [DOI:10.1017/S096249291000005X](https://doi.org/10.1017/S096249291000005X). Section, theorem and equation numbers follow the author's corrected copy of the article.
