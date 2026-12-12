# A gap test for norm recovery of an eigenspace projection

Let $A$ be a possibly unbounded self-adjoint operator on a separable complex Hilbert space and $a\in\mathbb R$. Write $P_a$ for its orthogonal spectral projection onto $\ker(A-aI)$, including the zero projection if $a$ is not an eigenvalue. Let $d=\inf\{|t-a|:t\in\sigma(A),\ t\ne a\}$, taking the infimum of the empty set to be $+\infty$. For every $\varepsilon>0$ one has the exact operator-norm error

$$
\left\|-i\varepsilon\bigl(A-(a+i\varepsilon)I\bigr)^{-1}-P_a\right\|=\frac{\varepsilon}{\sqrt{d^2+\varepsilon^2}},
$$

where the right side is zero for $d=+\infty$. Thus convergence to $P_a$ is in operator norm exactly when $a$ is not an accumulation point of $\sigma(A)$. At an accumulation point the error is one for **every** positive $\varepsilon$, although convergence on each fixed vector still holds. This applies to an embedded eigenvalue as well as to a point with no eigenvector.

## Depends on

- [Projection-valued measures on a Hilbert space](../projection-valued-measures.md): the singleton projection comes from the spectral measure, and its range consists of the vectors supported at that spectral value.
- [Essential range](../../integral-and-multiplication/multiplication-operators-on-l/essential-range.md): the essential range of a real multiplier consists of the points whose every open neighborhood has preimage of positive measure.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../separable-unbounded-spectral-multiplication.md): in multiplication coordinates write $A=M_h$ for a real measurable $h$ with its maximal domain. Its spectrum is the essential range of $h$: off that range the reciprocal $(h-z)^{-1}$ is essentially bounded and maps into the domain since $h/(h-z)=1+z/(h-z)$. At a point $t$ of the essential range, the normalized indicators of $\{|h-t|<1/j\}$ have residuals tending to zero, excluding a bounded inverse. The measure space in this model is finite. Here $P_a$ is multiplication by $1_{\{h=a\}}$, so the error multiplier vanishes exactly on that level and elsewhere has modulus $\varepsilon/\sqrt{(h-a)^2+\varepsilon^2}$.
- [Norm of an L² multiplication operator with measurable multiplier](../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md): take the essential supremum, not the value at $h=a$. Almost every $h$ lies in its essential range: the open complement is a countable union of rational intervals with null preimages. This gives the upper bound, including zero for empty punctured spectrum. For the lower bound, for each spectral point $t\ne a$, arbitrarily small neighborhoods of $t$ avoiding $a$ have nonzero projection. On them the error modulus approaches $\varepsilon/\sqrt{(t-a)^2+\varepsilon^2}$ uniformly as the neighborhoods shrink. Taking the supremum over such $t$ gives the stated expression even when $d=0$ is not attained.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the error multiplier tends pointwise to zero and has modulus at most one. Multiplying its squared modulus by the squared modulus of a fixed input gives an integrable majorant. The resulting vector norm tends to zero even when no uniform norm convergence occurs.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=144), AMS Graduate Studies in Mathematics 157 (2014), §4.1, (4.3)–(4.5), printed p. 132, for the eigenspace projection and the strong resolvent recovery formula. The exact operator-norm error and the gap criterion are deductions from the multiplier in (4.4) and the spectral support test in §3.1, Theorem 3.7, (3.55), p. 110.
