# Singular directions in the completion of a measure-defined form

Write $I=[0,1]$ and $m$ for Lebesgue measure on $I$. Let $\nu$ be a finite positive Borel measure on $I$. On the continuous representatives in $H=L^2(I,m;\mathbb C)$ set $q(f)=\int_I |f|^2\,d\nu$ and give $C(I;\mathbb C)$ the form norm $\|f\|_q^2=\|f\|_H^2+q(f)$. Write $\nu=w\,m+\nu_s$ with $\nu_s\perp m$. Its form-norm completion is canonically isometric to

$$
 L^2(I,(1+w)m;\mathbb C)\ \oplus\ L^2(I,\nu_s;\mathbb C).
$$

The map back to $H$, extending the inclusion of continuous functions, sends $(u,v)$ to $[u]_m$. Thus its kernel is the entire second summand, including when $\nu_s$ has no atoms. The form is closable in $H$ exactly when $\nu\ll m$. In that case the closed form has domain $L^2(I,(1+w)m)$ inside $H$ and value $\int_I w|u|^2\,dm$.

## Depends on

- [Hilbert space](hilbert-space.md): the form-norm completion consists of form-Cauchy sequences modulo sequences of vanishing form norm. The map to $H$ extends by continuity because $\|f\|_H\le\|f\|_q$. Closability means that a form-Cauchy sequence converging to zero in $H$ also has form norm tending to zero.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the two components are classes modulo different measures. On the starting domain there is no choice of representative: a continuous function that vanishes $m$-almost everywhere on $I$ vanishes everywhere, including the endpoints.

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): set $\lambda=m+\nu$. The form norm is exactly the $L^2(\lambda)$ norm, and continuous functions are dense for this single combined measure. Indeed extend $\lambda$ by zero to $\mathbb R$; it is finite on compact sets. Apply the density theorem with $p=2$ (or separately to real and imaginary parts) and restrict each smooth approximant to $I$. This proves surjectivity onto $L^2(\lambda)$, not just density in each component separately; with $\nu=0$ it gives density of the original domain in $H$ as well.
- [Lebesgue decomposition theorem](../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md): let $S\subset I$ be a measurable $m$-null carrier of $\nu_s$. The measure $\lambda$ equals $(1+w)m$ off $S$ and equals $\nu_s$ on $S$. Restricting a class to these complementary parts preserves the squared norm as the sum of its two squared norms and is onto: paste any two measurable representatives on $I\setminus S$ and $S$. Equivalently the map just takes the two classes of a single $\lambda$ representative, so it does not depend on the chosen carrier. The map to $H$ ignores $S$, and $(1+w)m$ has the same null sets as $m$ since $w$ is finite almost everywhere. Its kernel is therefore exactly $\{0\}\oplus L^2(\nu_s)$. By the Cauchy-sequence definition, closability is equivalent to the kernel being zero. If $\nu_s\ne0$, the constant one on $S$ has positive finite $L^2(\nu_s)$ norm and gives a nonzero kernel vector. If $\nu_s=0$, the map identifies the weighted space with its natural subspace in $H$; subtracting $\|u\|_H^2$ from its squared norm gives the stated closure.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=92), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.3, printed pp. 80–81, for the form-norm completion, its sequential closability criterion and the nonclosable point-evaluation example on the unit interval. Identifying the point-evaluation form’s completion with the ambient Hilbert space plus one scalar is posed as an exercise in the final sentence of the point-evaluation example, §2.3, printed p. 81. The decomposition for an arbitrary finite positive measure, its kernel and the corresponding closability criterion are deductions here.
