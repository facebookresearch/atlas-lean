# Computational adequacy for PCF with the parallel conditional

Let $P$ be a closed term of Plotkin's $\mathcal{L}_{PA}$ of ground type $\sigma$. Take any
constant $c$ of that type: $\mathit{tt}$ or $\mathit{ff}$ for $\sigma=o$, or a numeral
$k_n$ for $\sigma=\iota$, with $n$ any natural number including zero.

Write $\mathcal{A}_{PA}[\![P]\!]$ for the denotation of $P$ in the standard interpretation,
with flat ground domains and functions preserving directed suprema. Then

$$
\mathrm{Eval}_{PA}(P)=c
\quad\Longleftrightarrow\quad
\mathcal{A}_{PA}[\![P]\!] = \mathcal{A}_{PA}[\![c]\!].
$$

Here $\mathrm{Eval}_{PA}(P)=c$ means that some finite sequence of reductions in
$\mathcal{L}_{PA}$, possibly empty, takes $P$ to $c$. The denotations of $\mathit{tt}$,
$\mathit{ff}$ and $k_n$ are respectively the two corresponding truth values and $n$.

## Depends on

- [PCF with the parallel conditional](../pcf-with-the-parallel-conditional.md)

## Proof depends on

- [Plotkin's computability lemma for PCF with the parallel conditional](parallel-pcf-computability-lemma.md)

## Background

- [Computational adequacy for PCF](../../pcf-and-computational-adequacy/adequacy.md)

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977, <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>: Section 2, pages 226–230 (evaluation and denotations); Section 3, Theorem 3.1 on page 230; Section 4, pages 236–237 (parallel conditionals and the analogue of Theorem 3.1 for $\mathcal{L}_{PA}$ on page 237).
