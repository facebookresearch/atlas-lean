# Codon counts of the standard genetic code

In the standard genetic code the 61 sense codons are shared among the 20 amino acids: 2 amino acids have one codon, 9 have two, 1 has three, 5 have four and 3 have six.

**Setting.** Let $g$ be the [standard genetic code](standard-genetic-code.md), a map on the $4^3=64$ three-base words, of which 3 are stop codons and 61 are sense codons, as that page records (its table lists every codon once, and its three stop codons are UAA, UAG and UGA). For an amino acid $a$ let $n(a)=|g^{-1}(a)|$ be its number of codons.

**Statement.**

1. The numbers $n(a)$ are: 1 for Met and Trp; 2 for Asn, Asp, Cys, Gln, Glu, His, Lys, Phe and Tyr; 3 for Ile; 4 for Ala, Gly, Pro, Thr and Val; 6 for Arg, Leu and Ser. Hence $2\cdot1+9\cdot2+1\cdot3+5\cdot4+3\cdot6=61$.
2. Since $61>3\cdot20$, some amino acid has at least four codons; and since $61>20$, the code is not one-to-one on sense codons.

## Context

Undergraduate biochemistry. The source gives the 64 combinations of three bases, of which 61 code for the 20 standard amino acids and three are stop codons, as already recorded on the [standard genetic code](standard-genetic-code.md) page. Item 1 is read off the table, and item 2 is the pigeonhole principle. The fact that one amino acid can have several codons is what makes some base changes silent (see [outcomes of single-base changes](outcomes-of-single-base-changes-in-the-standard-genetic-code.md)).

## Depends on

- [Standard genetic code](standard-genetic-code.md)

## Proof depends on

- [Standard genetic code](standard-genetic-code.md)

## Expansion

Item 1: count the rows of the table on the [standard genetic code](standard-genetic-code.md) page; the counts were also checked by a short script over NCBI translation table 1. Item 2: if every amino acid had at most three codons there would be at most 60 sense codons.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 32, "Protein Synthesis", Section II.A, "Codons": the four mRNA bases produce 64 different combinations of three bases; 61 of the 64 codons code for the 20 standard amino acids; UAA, UAG and UGA are termination codons.
- A. Elzanowski and J. Ostell, *The Genetic Codes*, National Center for Biotechnology Information, last updated 23 September 2024, <https://www.ncbi.nlm.nih.gov/Taxonomy/Utils/wprintgc.cgi>, translation table 1, "The Standard Code": the codon assignments counted in item 1.
