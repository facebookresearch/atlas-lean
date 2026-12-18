# Haplotype-based population coverage of a peptide vaccine

Consider three loci with finite allele sets $A$, $B$ and $C$, one per locus, with decidable equality (for instance $\{1, \dots, M_A\}$, $\{1, \dots, M_B\}$ and $\{1, \dots, M_C\}$); an allele of one locus is never an allele of another. A haplotype is a triple $h = (a, b, c)$, which carries the three alleles $a$, $b$, $c$, and an individual is an ordered pair $g = (h_1, h_2)$ of haplotypes. For a haplotype frequency function $G$ on the haplotypes, the two inherited haplotypes being independent, the individual $g$ has weight

$$G(h_1)\, G(h_2).$$

Let $e(a) \in \mathbb N$ be the number of vaccine peptides predicted to bind the allele $a$, and let the hit count of $g$ be the sum of $e$ over the distinct alleles that $g$ carries, one at each locus homozygous in $g$ and two at each heterozygous locus:

$$C_g = \sum_{a \in \{a_1, b_1, c_1\} \cup \{a_2, b_2, c_2\}} e(a).$$

The **distribution of the per-individual hit count** is

$$P(n = k) = \sum_{g\,:\,C_g = k} G(h_1)\, G(h_2),$$

the weight of the individuals with exactly $k$ hits. The definition asks nothing of $G$.

## Sources

- G. Liu, B. Carter, T. Bricken, S. Jain, M. Viard, M. Carrington, D. K. Gifford, "Computationally
  optimized SARS-CoV-2 MHC class I and II vaccine formulations predicted to target human
  haplotype distributions", Cell Systems 11 (2020) 131-144, Eqs. (1)-(3),
  <https://doi.org/10.1016/j.cels.2020.06.009> (PMC7384425).
