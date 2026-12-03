# Standard genetic code

The standard genetic code is the rule that reads each three-base codon of a messenger RNA as one of the 20 standard amino acids or as a stop signal.

**Definition.** Let $\Sigma=\{\mathrm U,\mathrm C,\mathrm A,\mathrm G\}$ be the RNA bases, and let a codon be a word in $\Sigma^3$, read 5' to 3'; this is the [codon](../../../phylogenetics/substitution-models/codon-substitution-models-and-dn-ds/codon.md) of the codon models, with U in place of T. Let $\mathcal A$ be the set of the 20 standard amino acids. The *standard genetic code* is the map $g:\Sigma^3\to\mathcal A\cup\{\mathrm{Stop}\}$ given by

| Amino acid | Codons |
| --- | --- |
| Ala | GCU, GCC, GCA, GCG |
| Arg | CGU, CGC, CGA, CGG, AGA, AGG |
| Asn | AAU, AAC |
| Asp | GAU, GAC |
| Cys | UGU, UGC |
| Gln | CAA, CAG |
| Glu | GAA, GAG |
| Gly | GGU, GGC, GGA, GGG |
| His | CAU, CAC |
| Ile | AUU, AUC, AUA |
| Leu | UUA, UUG, CUU, CUC, CUA, CUG |
| Lys | AAA, AAG |
| Met | AUG |
| Phe | UUU, UUC |
| Pro | CCU, CCC, CCA, CCG |
| Ser | UCU, UCC, UCA, UCG, AGU, AGC |
| Thr | ACU, ACC, ACA, ACG |
| Trp | UGG |
| Tyr | UAU, UAC |
| Val | GUU, GUC, GUA, GUG |
| Stop | UAA, UAG, UGA |

A codon $c$ is a *sense codon* if $g(c)\in\mathcal A$ and a *stop codon* (termination or nonsense codon) if $g(c)=\mathrm{Stop}$.

## Context

Undergraduate biochemistry and molecular biology. This is NCBI translation table 1. Several organisms and organelles use variant codes, listed by NCBI as other translation tables, which change some of these assignments; the pages in this folder use table 1 only. The map only says what each codon means; where translation starts is not part of it.

## Depends on

- [Codon as a triple of nucleotides](../../../phylogenetics/substitution-models/codon-substitution-models-and-dn-ds/codon.md)

## Proof depends on

None.

## Expansion

The table is NCBI translation table 1, read from its five aligned rows (amino acids and the three bases of each codon), with T written as U. Each of the 64 codons appears exactly once.

## Sources

- A. Elzanowski and J. Ostell, *The Genetic Codes*, National Center for Biotechnology Information, last updated 23 September 2024, <https://www.ncbi.nlm.nih.gov/Taxonomy/Utils/wprintgc.cgi>, translation table 1, "The Standard Code": the amino acid for each of the 64 codons, with stop codons TAA, TAG and TGA.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 32, "Protein Synthesis", Section II.A, "Codons": the four mRNA bases give 64 combinations of three bases, so each codon is a triplet code for an amino acid; 61 of the 64 codons code for the 20 standard amino acids; UAA, UAG and UGA do not code for amino acids and are termination codons, also called stop or nonsense codons.
