# Induced sums and the occupation identity

Let $T$ preserve a [$\sigma$-finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md) $\mu$ on a [measurable space](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md) $(X,\mathcal A)$, and suppose $T$ is [conservative](wandering-and-conservative-parts.md) and [ergodic](return-clock-and-section-law.md). Fix a measurable set $Y\subseteq X$ with $0<\mu(Y)<\infty$, and let $T_Y$ and $\varphi$ be its [induced map and positive return time](return-clock-and-section-law.md). For a nonnegative [measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) $f:X\to[0,\infty]$, let $f_Y$ be its [induced function](induced-function.md). Write $S_nf(x)=\sum_{j=0}^{n-1}f(T^jx)$, $S_m^Yh(y)=\sum_{j=0}^{m-1}h(T_Y^jy)$, and $\varphi_m=S_m^Y\varphi$. Then, for each integer $m\ge1$ and [almost every](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md) $y\in Y$,

$$
S_{\varphi_m(y)}f(y)=S_m^Yf_Y(y),
$$

and, for the [lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md),

$$
\int_X f\,d\mu=\int_Y f_Y\,d\mu.
$$

## Expansion

- Prove that the orbit segment with indices $0,\ldots,\varphi_m(y)-1$ [partitions](../../../Combinatorics/set-partitions/noncrossing-partitions/noncrossing-partitions-and-the-refinement-order/set-partition.md) into $m$ excursions of lengths $\varphi(T_Y^jy)$, $0\le j<m$, for almost every $y\in Y$ (Zweimüller, 2009, Section 3, proof of Lemma 2(i), p. 14).
- Prove that $\int_Y(1_B)_Y\,d\mu=\sum_{n=0}^{\infty}\int_Y1_{\{\varphi>n\}}(y)1_B(T^ny)\,d\mu(y)$ for every measurable $B\subseteq X$ (Zweimüller, 2009, Section 3, proof of Lemma 2(ii), p. 15).

## Depends on

- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [What it means for the invariant measure to be σ-finite](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Which part of a system can wander?](wandering-and-conservative-parts.md)
- [Return times, invariant section probability and induced ergodicity](return-clock-and-section-law.md)
- [Summing an observable over one excursion](induced-function.md)

## Proof depends on

- [Return times, invariant section probability and induced ergodicity](return-clock-and-section-law.md)
- [Summing an observable over one excursion](induced-function.md)
- [Set partition](../../../Combinatorics/set-partitions/noncrossing-partitions/noncrossing-partitions-and-the-refinement-order/set-partition.md)

## Sources

- R. Zweimüller, [*Surrey Notes on Infinite Ergodic Theory*](https://mat.univie.ac.at/~zweimueller/MyPub/SurreyNotes.pdf#page=14), author-hosted lecture notes, slightly revised version of 8 April 2009, read with SHA-256 556ab5c69121177034884e03262ffb8cf47bb31384ad28ffd18bc8e9eabacfb9: Section 3, Lemma 2, (3.9)–(3.10), and its proof, pp. 14–15; Section 2, Proposition 3, (2.5).
