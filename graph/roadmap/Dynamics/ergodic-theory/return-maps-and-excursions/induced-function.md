# Summing an observable over one excursion

Let $T$ preserve a [$\sigma$-finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md) $\mu$ on a [measurable space](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md) $(X,\mathcal A)$, and suppose $T$ is [conservative](wandering-and-conservative-parts.md) and [ergodic](return-clock-and-section-law.md). Fix a measurable set $Y\subseteq X$ with $0<\mu(Y)<\infty$, and write $\varphi$ for its [positive return time](return-clock-and-section-law.md). For a nonnegative [measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) $f:X\to[0,\infty]$, define its induced function on recurrent points $y\in Y$ by

$$
f_Y(y)=\sum_{j=0}^{\varphi(y)-1}f(T^jy).
$$

## Depends on

- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [What it means for the invariant measure to be σ-finite](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Which part of a system can wander?](wandering-and-conservative-parts.md)
- [Return times, invariant section probability and induced ergodicity](return-clock-and-section-law.md)

## Proof depends on

None.

## Sources

R. Zweimüller, [*Surrey Notes on Infinite Ergodic Theory*](https://mat.univie.ac.at/~zweimueller/MyPub/SurreyNotes.pdf#page=14), author-hosted lecture notes, slightly revised version of 8 April 2009, read with SHA-256 556ab5c69121177034884e03262ffb8cf47bb31384ad28ffd18bc8e9eabacfb9: Section 3, (3.8), p. 14.
