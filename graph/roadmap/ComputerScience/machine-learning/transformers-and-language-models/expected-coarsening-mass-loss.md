# Expected positive mass loss under coarsening

Let $Y$ be a nonempty finite set and $p$ a random probability mass function on $Y$ with law $\nu$. Fix a partition $\Pi$ of $Y$ into nonempty blocks and a nonempty subset $S\subseteq Y$, neither depending on the draw of $p$. For a probability mass function $q$, write $q(S)=\sum_{y\in S}q(y)$, and for $a\in\mathbb R$ write $a_+=\max\{a,0\}$. Then

$$
\mathbb E_{p\sim\nu}\!\left[(p(S)-p^\Pi(S))_+\right]
\le |Y\setminus S|\,\max_{y\in S}\mathbb E_{p\sim\nu}[p(y)].
$$

## Depends on

- [Coarsening a distribution by a partition](../calibration-fairness-and-language-generation/calibrated-hallucination/coarsen.md)

## Proof depends on

None.

## Sources

- A. T. Kalai and S. S. Vempala, *Calibrated Language Models Must Hallucinate*, STOC 2024, arXiv:2311.14648v3, §6, Lemma 2 and its proof, pp. 14–15.
