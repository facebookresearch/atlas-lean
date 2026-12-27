# Computational adequacy for PCF with the parallel conditional and the existential

Let $P$ be any closed ground term of Plotkin's $\mathcal{L}_{PA+\exists}$, including terms
using the continuous existential $\exists : (\iota \to o) \to o$. Let $c$ be a constant of
the same type: either truth value $\mathit{tt}$ or $\mathit{ff}$ at type $o$, or any numeral
$k_n$ with $n \ge 0$ at type $\iota$.

Write $\mathcal{A}_{PA+\exists}[\![P]\!]$ for the denotation of $P$ in the standard
interpretation with flat ground domains and functions preserving directed suprema. Write
$\mathrm{Eval}_{PA+\exists}(P)=c$ when some finite sequence of reductions of the extended
language, possibly empty, takes $P$ to $c$. Then

$$
\mathrm{Eval}_{PA+\exists}(P)=c
\quad\Longleftrightarrow\quad
\mathcal{A}_{PA+\exists}[\![P]\!] = \mathcal{A}_{PA+\exists}[\![c]\!].
$$

## Depends on

- [PCF with the parallel conditional](../pcf-with-the-parallel-conditional.md)
- [Plotkin's definability theorem](../plotkin-s-definability-theorem.md)

## Proof depends on

- [Computability of terms in PCF with the parallel conditional and the existential](parallel-pcf-existential-computability.md)

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977, <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>: Section 2, pages 226–230 (programs and standard interpretation); Section 5, pages 250–251 (the existential and its interpretation) and page 254 (rules (18), (III1) and (III2), evaluation and its equivalence with equality of denotations).
