# Full abstraction of PCF with the parallel conditional and the existential

Let $\mathcal{L}_{PA+\exists}$ be Plotkin's PCF with both the parallel conditional and the
continuous existential $\exists : (\iota \to o) \to o$.

For terms $M$ and $N$ of the same type, possibly open, write $M \sqsubseteq_{PA+\exists} N$
when the following holds for every context $C$ of the extended language making $C[M]$ and
$C[N]$ closed ground terms: if $C[M]$ reduces in finitely many steps to a constant $c$, then
so does $C[N]$, with the same $c$. The constants observed are truth values at type $o$ and
numerals at type $\iota$. Write $M \simeq_{PA+\exists} N$ for approximation in both directions.

Write $\mathcal{A}_{PA+\exists}[\![M]\!](\rho)$ for the standard denotation of $M$ under an
environment $\rho$ assigning each variable an element of its type's domain. The order
$\sqsubseteq$ is flat at ground types and pointwise on functions preserving directed suprema.
Then

$$
M \sqsubseteq_{PA+\exists} N
\quad\Longleftrightarrow\quad
\forall \rho,\quad \mathcal{A}_{PA+\exists}[\![M]\!](\rho) \sqsubseteq \mathcal{A}_{PA+\exists}[\![N]\!](\rho),
$$

$$
M \simeq_{PA+\exists} N
\quad\Longleftrightarrow\quad
\forall \rho,\quad \mathcal{A}_{PA+\exists}[\![M]\!](\rho) = \mathcal{A}_{PA+\exists}[\![N]\!](\rho).
$$

## Depends on

- [PCF with the parallel conditional](pcf-with-the-parallel-conditional.md)
- [Plotkin's definability theorem](plotkin-s-definability-theorem.md)

## Proof depends on

- [Computational adequacy for PCF with the parallel conditional and the existential](parallel-pcf/parallel-pcf-existential-adequacy.md)
- [Finite elements are definable in PCF with the parallel conditional and the existential](parallel-pcf/parallel-pcf-existential-finite-elements.md)

## Remarks

The source's claims beyond the statement above. Plotkin (§5, p. 254) also states the
Church–Rosser property for reduction of $\mathcal{L}_{PA+\exists}$ terms of type $o$: if
such a term reduces in zero or more steps to each of two terms, both can reduce in zero or
more steps to a common term.

## Related results

- [Full abstraction of PCF with the parallel conditional](parallel-pcf/parallel-pcf-full-abstraction.md)

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977, <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>: Section 4, pages 233–234 (operational and denotational comparisons) and the proof of Theorem 4.3 on page 240; Section 5, pages 250–251 (the existential and its interpretation) and page 254 (rules (18), (III1) and (III2), the Church–Rosser property, the computability lemma for $\exists$ and the extension of Theorem 4.3).
