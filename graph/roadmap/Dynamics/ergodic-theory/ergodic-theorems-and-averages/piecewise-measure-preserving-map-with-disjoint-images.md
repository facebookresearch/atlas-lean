# A piecewise measure-preserving map with disjoint images preserves a finite measure

Let $(X,\mathcal A,\nu)$ be a measure space and let $Y\in\mathcal A$ with $\nu(Y)<\infty$. Let $(C_i)_{i\in I}$ be a countable family of pairwise disjoint measurable subsets of $Y$ with $\nu(Y\setminus\bigcup_iC_i)=0$. For each $i\in I$ let $\Phi_i:X\to X$ be a measurable bijection with measurable inverse that preserves $\nu$, that is, $\nu(\Phi_i^{-1}(A))=\nu(A)$ for all $A\in\mathcal A$. Suppose that

- $\nu(\Phi_i(C_i)\setminus Y)=0$ for every $i$;
- $\nu(\Phi_i(C_i)\cap\Phi_k(C_k))=0$ for $i\ne k$.

Let $T:Y\to X$ be any map with $T=\Phi_i$ on $C_i$ for every $i$. On $Y\setminus\bigcup_iC_i$ the map $T$ is arbitrary, so let $\bar\nu$ be the [completion](../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md) of $\nu$. Then for every $A\in\mathcal A$ with $A\subseteq Y$ the set $T^{-1}(A)$ is measurable for $\bar\nu$, and

$$
\bar\nu(T^{-1}(A))=\nu(A).
$$

If $T$ is measurable for $\mathcal A$, then $T^{-1}(A)\in\mathcal A$ and $\nu(T^{-1}(A))=\nu(A)$.

Moreover the images cover $Y$ up to a null set: $\nu(Y\setminus\bigcup_i\Phi_i(C_i))=0$. The hypothesis $\nu(Y)<\infty$ cannot be dropped, not even for a single piece $C_1=Y$.

## Depends on

- [Transporting a measure exactly](measure-preserving-transformations/transporting-a-measure-exactly.md), for measure-preserving maps
- [Completion of a measure](../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md)

## Proof depends on

- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md), for countable additivity
- [Disjointness up to a null intersection](../../../MeasureTheory/measures/measures-and-countable-additivity/almost-everywhere-disjoint-sets/disjointness-up-to-a-null-intersection.md), for the images of the pieces
- [Removing a subset of finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/finite-measure-difference.md), for the step that uses $\nu(Y)<\infty$

## Expansion

- Source check: look for the statement in a textbook on ergodic theory, for instance where interval exchange maps are shown to preserve Lebesgue measure.

## Sources

- I. P. Cornfeld, S. V. Fomin and Ya. G. Sinai, *Ergodic Theory*, Grundlehren der mathematischen Wissenschaften 245, Springer, 1982, Chapter 5, for interval exchange transformations, a standard example, as background.
- The statement in this form is derived here.
