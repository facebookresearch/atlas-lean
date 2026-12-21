# Singular directions in the completion of a measure-defined form

Write $I=[0,1]$ and $m$ for Lebesgue measure on $I$. Let $\nu$ be a finite positive Borel measure on $I$. On the continuous representatives in $H=L^2(I,m;\mathbb C)$ set $q(f)=\int_I |f|^2\,d\nu$ and give $C(I;\mathbb C)$ the form norm $\|f\|_q^2=\|f\|_H^2+q(f)$. Write $\nu=w\,m+\nu_s$ with $\nu_s\perp m$. Its form-norm completion is canonically isometric to

$$
 L^2(I,(1+w)m;\mathbb C)\ \oplus\ L^2(I,\nu_s;\mathbb C).
$$

The map back to $H$, extending the inclusion of continuous functions, sends $(u,v)$ to $[u]_m$. Thus its kernel is the entire second summand, including when $\nu_s$ has no atoms. The form is closable in $H$ (every sequence of continuous functions that is Cauchy for $\|\cdot\|_q$ and tends to $0$ in $H$ tends to $0$ for $\|\cdot\|_q$) exactly when $\nu\ll m$. In that case the closed form has domain $L^2(I,(1+w)m)$ inside $H$ and value $\int_I w|u|^2\,dm$.

## Depends on

- [Closability and closure of a semibounded quadratic form](../../operator-theory/spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/closure-of-a-semibounded-form.md)
- [Hilbert space](hilbert-space.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue decomposition theorem](../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Lebesgue decomposition theorem](../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)

## Expansion

A good expansion links:

- the form-norm completion of a nonnegative form, its sequential closability criterion and the closure of a closable form (a definition page; Teschl, §2.3, printed pp. 80–81);
- the completion of an inner product space, with the unique extension of a linear isometry from a dense subspace into a Hilbert space;
- the unique extension by continuity of a bounded linear map from a dense subspace;
- a continuous function on $I$ that vanishes Lebesgue-almost everywhere vanishes everywhere.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=92), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.3, printed pp. 80–81, for the definitions used here: the form-norm completion and its sequential closability criterion. The same section shows that the point-evaluation form on the unit interval is not closable, and the identification of its completion with the ambient Hilbert space plus one scalar is posed there as an exercise, printed p. 81.

For arbitrary finite positive measures, the direct-sum completion, the kernel of its map to the ambient space, the absolute-continuity criterion and the closed form are established in the accompanying argument. The main result is derived here.
