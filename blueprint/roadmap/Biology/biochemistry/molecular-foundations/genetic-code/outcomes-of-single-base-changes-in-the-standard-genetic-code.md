# Outcomes of single-base changes in the standard genetic code

Changing one base of a sense codon gives one of nine new codons. Over all 61 sense codons of the standard genetic code that makes 549 changes: 134 are silent (same amino acid), 392 are missense (a different amino acid) and 23 are nonsense (a stop codon). No change at the second position is silent.

**Setting.** Let $g$ be the [standard genetic code](standard-genetic-code.md) and $S$ its set of 61 sense codons. A *single-base change* is an ordered pair $(c,c')$ with $c\in S$ and $c'$ differing from $c$ at exactly one position, as on the [single-change page](../../../phylogenetics/substitution-models/codon-substitution-models-and-dn-ds/is-single-change.md). Each codon has $3\cdot3=9$ such neighbours, one for each other base at each position. Call a change *silent* if $g(c')=g(c)$, *missense* if $g(c')$ is a different amino acid, and *nonsense* if $g(c')=\mathrm{Stop}$.

**Statement.**

1. There are $61\cdot9=549$ single-base changes from sense codons.
2. Of these, 134 are silent, 392 are missense and 23 are nonsense.
3. By the position changed:

| Position | Silent | Missense | Nonsense | Total |
| --- | --- | --- | --- | --- |
| 1 | 8 | 166 | 9 | 183 |
| 2 | 0 | 176 | 7 | 183 |
| 3 | 126 | 50 | 7 | 183 |
| All | 134 | 392 | 23 | 549 |

## Context

Undergraduate biochemistry and molecular biology. The source names the three results of a point mutation in a coding region: silent, when the new codon codes for the same amino acid; missense, when it codes for a different one; and nonsense, when it is a termination codon. This page counts them over the code table. Most silent changes are at the third position, and none at the second. These are counts of possible changes, each counted once; they are not rates, since real mutations are not equally likely, and the 27 changes that start from a stop codon are not included.

## Depends on

- [Standard genetic code](standard-genetic-code.md)
- [Codons differing at exactly one position](../../../phylogenetics/substitution-models/codon-substitution-models-and-dn-ds/is-single-change.md)

## Proof depends on

- [Standard genetic code](standard-genetic-code.md)
- [Codons differing at exactly one position](../../../phylogenetics/substitution-models/codon-substitution-models-and-dn-ds/is-single-change.md)

## Expansion

Item 1: three positions, three other bases at each. Items 2 and 3 are a finite count over the 549 pairs, done by a short script over NCBI translation table 1 and checked to add up (each row of the table sums to $61\cdot3=183$). Some row entries can be seen by hand: a second-position change never keeps the amino acid, because no two codons that differ only at the second position code for the same amino acid in the table.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 32, "Protein Synthesis", Section II.C, "Consequences of altering the nucleotide sequence": changing a single base in the coding region of an mRNA can lead to one of three results; silent, the changed codon codes for the same amino acid; missense, it codes for a different amino acid; nonsense, it creates a termination codon.
- A. Elzanowski and J. Ostell, *The Genetic Codes*, National Center for Biotechnology Information, last updated 23 September 2024, <https://www.ncbi.nlm.nih.gov/Taxonomy/Utils/wprintgc.cgi>, translation table 1, "The Standard Code": the codon assignments over which items 2 and 3 are counted.
