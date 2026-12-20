# Completing the squared point-evaluation form adds an independent scalar

Fix $c\in[0,1]$ and take the complex Hilbert space $H=L^2((0,1),dx)$. Give $C([0,1];\mathbb C)$ the form norm

$$\|v\|_q^2=\int_0^1|v(x)|^2\,dx+|v(c)|^2.$$

The map $v\mapsto([v],v(c))$ extends to a surjective linear isometry from its completion onto $H\oplus\mathbb C$, with norm $\|(u,z)\|^2=\|u\|_2^2+|z|^2$. In this completion the value at $c$ is a separate coordinate: it is not determined by the ambient $L^2$ class.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): $[v]$ is the class modulo equality almost everywhere. Continuous representatives agreeing almost everywhere coincide throughout the closed interval by continuity.
- [Inner product on a finite ℓ² product of inner product spaces](../hilbert-direct-sum-finite.md): use the two-coordinate Hilbert direct sum, not the supremum norm.

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): extend $u\in H$ by zero to the line and approximate its real and imaginary parts by smooth compactly supported functions. Restriction gives $v_n\in C([0,1];\mathbb C)$ with $\|v_n-u\|_2<1/n$. Given any target $z\in\mathbb C$, put $h_m(x)=\max(0,1-m|x-c|)$. Then $h_m(c)=1$ and $\|h_m\|_2\le\sqrt{2/m}$ even at the endpoints. For each $n$ choose $m$ large enough that $|z-v_n(c)|\sqrt{2/m}<1/n$. The corrected function $w_n=v_n+(z-v_n(c))h_m$ has value exactly $z$ and $\|w_n-u\|_2<2/n$.
- [Hilbert space](hilbert-space.md): the displayed map is linear and isometric by the very definition of the form norm. Its range is dense by the correction argument. A Cauchy sequence of images has limits in both complete coordinates $L^2$ and $\mathbb C$; two sequences give the same pair precisely when their form-norm difference tends to zero. This realizes the entire completion as claimed.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=93), AMS Graduate Studies in Mathematics 157 (2014), §2.3, example spanning printed pp. 80–81. The completion identity is posed as an exercise in the last sentence of the example on p. 81. The shrinking tents are used there to show nonclosability; the argument above verifies surjectivity for every prescribed pair.
