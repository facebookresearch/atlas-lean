# Induced sums and the occupation identity

Let $T$ preserve a [$\sigma$-finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md) $\mu$ on a measurable space $(X,\mathcal A)$, and suppose $T$ is [conservative](wandering-and-conservative-parts.md) and [ergodic](return-clock-and-section-law.md). Fix a measurable set $Y\subseteq X$ with $0<\mu(Y)<\infty$, and let $T_Y$ and $\varphi$ be its [induced map and positive return time](return-clock-and-section-law.md). For a nonnegative [measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) $f:X\to[0,\infty]$, let $f_Y$ be its [induced function](induced-function.md). Write $S_nf(x)=\sum_{j=0}^{n-1}f(T^jx)$, $S_m^Yh(y)=\sum_{j=0}^{m-1}h(T_Y^jy)$, and $\varphi_m=S_m^Y\varphi$. Then, for each integer $m\ge1$,

$$
S_{\varphi_m(y)}f(y)=S_m^Yf_Y(y)
\quad\text{for almost every }y\in Y,
$$

and

$$
\int_X f\,d\mu=\int_Y f_Y\,d\mu.
$$

## Expansion

- Prove that the orbit segment with indices $0,\ldots,\varphi_m(y)-1$ partitions into $m$ excursions of lengths $\varphi(T_Y^jy)$, $0\le j<m$, for almost every $y\in Y$ (Zweimüller, 2009, Section 3, proof of Lemma 2(i), p. 14).
- Prove that $\mu(B)=\sum_{n=0}^{\infty}\mu(Y\cap\{\varphi>n\}\cap T^{-n}B)$ for every measurable $B\subseteq X$ (used without proof in Zweimüller, 2009, Section 3, proof of Lemma 2(ii), p. 15).
- Prove that $\int_Y(1_B)_Y\,d\mu=\sum_{n=0}^{\infty}\int_Y1_{\{\varphi>n\}}(y)1_B(T^ny)\,d\mu(y)$ for every measurable $B\subseteq X$ (Zweimüller, 2009, Section 3, proof of Lemma 2(ii), p. 15).
- Prove that the integral identity for indicators extends to every nonnegative measurable $f:X\to[0,\infty]$ (stated without proof in Zweimüller, 2009, Section 3, proof of Lemma 2, p. 15).

## Depends on

- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [What it means for the invariant measure to be σ-finite](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Which part of a system can wander?](wandering-and-conservative-parts.md)
- [Return times, invariant section probability and induced ergodicity](return-clock-and-section-law.md)
- [Summing an observable over one excursion](induced-function.md)

## Proof depends on

- [Return times, invariant section probability and induced ergodicity](return-clock-and-section-law.md)
- [Summing an observable over one excursion](induced-function.md)

## Remarks

The source's claims beyond the statement above. For a measurable set $B$ disjoint from $Y$ with $\mu(B)<\infty$, the occupation identity for $1_B$ can also be obtained by inducing on $Y\cup B$: the return time to $Y$ in that induced system is one plus the number of visits to $B$ in the excursion, and Kac's theorem for that system gives the identity; splitting a general set along $Y$ and monotone convergence reduce the general case to this one (Orsay M2 ergodic theory homework 2024–25, Part II(4b)(i)–(ii), p. 2).

## Sources

- R. Zweimüller, [*Surrey Notes on Infinite Ergodic Theory*](https://mat.univie.ac.at/~zweimueller/MyPub/SurreyNotes.pdf#page=14), author-hosted lecture notes: Section 3, Lemma 2, (3.9)–(3.10), and its proof, pp. 14–15; Section 2, Proposition 3, (2.5).
- [Orsay M2 ergodic theory, 2024–25 homework](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/DM_TheoErg2024.pdf), Part II(4b), p. 2; [English version](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/DM_TheoErg2024_en.pdf).
