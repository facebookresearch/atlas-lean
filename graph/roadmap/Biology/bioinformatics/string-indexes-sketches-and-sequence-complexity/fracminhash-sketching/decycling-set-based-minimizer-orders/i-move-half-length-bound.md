# Half-length bound for I-moves over arbitrary alphabets

Let $k \ge 1$ and let $M$ be a minimum decycling set in the de Bruijn graph on the $k$-mers over a finite alphabet $\Sigma$, with arcs given by suffix–prefix overlaps of length $k-1$. Thus $M$ has minimum size among sets meeting every directed cycle. Write $L(M)$ for the maximum number of vertices in a path avoiding $M$, or zero if no vertex remains.

For $f \in \Sigma^{k-1}$, put $\mathrm{lc}(f)=\{af:a\in\Sigma\}$ and $\mathrm{rc}(f)=\{fa:a\in\Sigma\}$. Suppose that for each $a\in\Sigma$ at least one of $af$ and $fa$ belongs to $M$, but neither companion set is contained in $M$. The valid I-move at $f$ gives $fM=(M\setminus\mathrm{lc}(f))\cup\mathrm{rc}(f)$.

**Proposition (I-move decrease).** Then $L(M) \le 2L(fM) + 1$.

## Depends on

- [Arc of the complete de Bruijn graph](../de-bruijn-adj.md)
- [Decycling set of the de Bruijn graph](../is-decycling-set.md)
- [Minimum decycling set](../is-minimum-decycling-set.md)
- [Left companions](../../moves-between-minimum-decycling-sets/left-companions.md)
- [Right companions](../../moves-between-minimum-decycling-sets/right-companions.md)
- [Valid I-move](../../moves-between-minimum-decycling-sets/is-valid-imove.md)
- [F-move](../../moves-between-minimum-decycling-sets/f-move.md)
- [Remaining path length](../../moves-between-minimum-decycling-sets/remaining-path-length.md)

## Proof depends on

- [A path that avoids a decycling set contains at most one right companion of a word](../../moves-between-minimum-decycling-sets/one-right-companion-on-a-path-avoiding-a-decycling-set.md)
- [F-moves preserve decycling sets](../../moves-between-minimum-decycling-sets/f-move-2.md), for the finiteness of $L(fM)$
- [Walks that avoid a decycling set repeat no vertex](../../moves-between-minimum-decycling-sets/injective-of-forall-not-mem.md)

## Related results

- [An I-move over the binary alphabet keeps about half the remaining path length](../../moves-between-minimum-decycling-sets/remaining-path-length-le-two-mul-f-move.md), the case of two letters
- [How far an I-move can lower the remaining path length](../../moves-between-minimum-decycling-sets/remaining-path-length-le-f-move-of-ncard.md), a bound by the number of added right companions

## Sources

- Guillaume Marçais, Dan DeBlasio and Carl Kingsford, "Sketching Methods with Small Window Guarantee Using Minimum Decycling Sets", Journal of Computational Biology 31(7) (2024), 597–615, <https://doi.org/10.1089/cmb.2024.0544>: Section 1 (window guarantee and decycling sets), Section 4 (pure cycling registers and minimum decycling sets; Section 4.1, F-moves and Propositions 1 and 2; Section 4.2, I-moves; Section 4.3, Conjectures 1 and 2), Section 5.2 (remaining path length, Proposition 7), Section 8.1 (Lemma 1 and its proof); open copy: <https://par.nsf.gov/servlets/purl/10572285>. Preprint version: arXiv:2311.03592v1 (2023), with Lemma 1 in its Supplementary Material, Section 2, <https://doi.org/10.48550/arXiv.2311.03592>.
