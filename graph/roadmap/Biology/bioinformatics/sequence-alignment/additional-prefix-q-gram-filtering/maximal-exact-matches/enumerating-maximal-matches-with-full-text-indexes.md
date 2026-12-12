# Enumerating maximal matches with full-text indexes

This node covers algorithms that list the [maximal exact matches and maximal unique matches](is-maximal-match.md) of a reference and a query, of length at least a given minimum, from a [suffix tree](../../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/suffix-tree/suffix-tree.md) or from an enhanced suffix array (a [suffix array](../../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/suffix-array/suffix-array.md) with further tables, such as the table of longest common prefixes of neighbouring suffixes), together with their running time and space.

## Depends on

- [Maximal exact matches and maximal unique matches](is-maximal-match.md)
- [Suffix tree](../../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/suffix-tree/suffix-tree.md)
- [Suffix array](../../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/suffix-array/suffix-array.md)

## Proof depends on

None.

## Expansion

A good expansion states each result from a source that proves it, with every hypothesis that source uses:

- the notions of one string that Abouelhoda, Kurtz and Ohlebusch use (Section 3.1, pp. 57–58), with the cases at the ends of the string, which they leave out: "This definition has to be extended to the cases $i_1 = 0$ or $i_2 = 0$, but throughout the paper we do not explicitly state boundary cases like these." (footnote 1, p. 58). The pages on the [maximal repeated pair of a string](../../../string-indexes-sketches-and-sequence-complexity/external-memory-bwt-and-lcp-construction/is-maximal-repeated-pair.md) and the [maximal repeat of a string](../../../string-indexes-sketches-and-sequence-complexity/external-memory-bwt-and-lcp-construction/is-maximal-repeat.md) fix those cases; a page that uses this source checks its definitions against them and states a supermaximal repeat with the same conventions;
- their Lemma 3.5 (Section 3.4, p. 60), on the maximal unique matches of their Definition 3.4, which differs from the definition this node depends on (see that page), and how the two definitions relate, from a source or a proof;
- running-time and space bounds, each with the alphabet and the model of computation its source fixes. That source writes, in Section 2 (p. 56): "To simplify analysis, we suppose that the size of the alphabet is a constant, and that $n < 2^{32}$." A bound $O(n + m + z)$ for listing all maximal exact or unique matches of length at least $L$, with $z$ the number of matches listed, needs a source that proves it as stated.

## Sources

- M. I. Abouelhoda, S. Kurtz and E. Ohlebusch, *Replacing suffix trees with enhanced suffix arrays*, J. Discrete Algorithms 2 (2004), 53–86, <https://doi.org/10.1016/S1570-8667(03)00065-0>: Section 2 (p. 56), Section 3.1 (pp. 57–58), Section 3.4 (pp. 60–61) and Section 5.1 (pp. 63–65).
- G. Marçais, A. L. Delcher, A. M. Phillippy, R. Coston, S. L. Salzberg and A. Zimin, *MUMmer4: A fast and versatile genome alignment system*, PLoS Comput. Biol. 14(1) (2018), e1005944, <https://doi.org/10.1371/journal.pcbi.1005944>: section "Design and implementation", subsections "MUMmer3 implementation" (p. 3) and "MUMmer4 implementation" (p. 4).
