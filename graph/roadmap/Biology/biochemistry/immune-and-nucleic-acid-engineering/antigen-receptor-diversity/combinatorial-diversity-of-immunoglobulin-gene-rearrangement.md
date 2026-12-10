# Combinatorial diversity of immunoglobulin gene rearrangement

A heavy-chain variable region is assembled from one V, one D and one J gene, and a light-chain variable region from one V and one J gene. Counting each choice of genes once, the number of heavy-chain combinations is the product of the three gene counts, the number of light-chain combinations is the sum over the kappa and lambda loci of the V count times the J count, and pairing multiplies the two. With 38–46 functional IGHV genes, 23 IGHD and 6 IGHJ genes, there are 5,244 to 6,348 heavy-chain combinations; with 31–35 IGKV and 5 IGKJ genes, 155 to 175 kappa combinations.

**Setting.** Per haploid genome, the heavy-chain locus has $v_H\ge1$ V genes, $d_H\ge1$ D genes and $j_H\ge1$ J genes that can be used; the kappa locus has $v_\kappa,j_\kappa\ge1$ usable V and J genes; the lambda locus has $v_\lambda,j_\lambda\ge1$. A *heavy-chain combination* is a choice of one V, one D and one J gene of the heavy-chain locus; a *light-chain combination* is a choice of one V and one J gene of the same light-chain locus, kappa or lambda; a *pairing* is a heavy-chain combination together with a light-chain combination. The model counts combinations of genes only: it leaves out junctional diversity, somatic hypermutation, pseudogenes and differences between haplotypes, and it treats every combination as possible.

**Statement.**

1. There are $H=v_Hd_Hj_H$ heavy-chain combinations and $L=v_\kappa j_\kappa+v_\lambda j_\lambda$ light-chain combinations.
2. There are $HL$ pairings.
3. Each count is strictly increasing in each gene count; for example, one more heavy-chain V gene adds $d_Hj_H$ heavy-chain combinations.
4. With the counts given by the first source, $v_H\in\{38,\dots,46\}$, $d_H=23$ and $j_H=6$, $H$ lies between $38\cdot23\cdot6=5{,}244$ and $46\cdot23\cdot6=6{,}348$. With $v_\kappa\in\{31,\dots,35\}$ and $j_\kappa=5$, $v_\kappa j_\kappa$ lies between $155$ and $175$, so heavy-and-kappa pairings number between $5{,}244\cdot155=812{,}820$ and $6{,}348\cdot175=1{,}110{,}900$.

## Context

Adaptive immunity. The first source gives the gene counts used in item 4 for the human loci and names combinatorial diversity, junctional diversity, somatic hypermutation and heavy–light pairing as the sources of antibody diversity; this page covers only the first and the last. The second source notes that combinatorial diversity is usually calculated by multiplying together the numbers of functional V, D and J genes, and warns that this treats all genes as equal and all combinations as equally likely, while gene usage in real repertoires is biased. The counts here are numbers of possible combinations, not frequencies. The page gives no lambda numbers because the first source does not state the number of functional IGLJ genes in the same place. Items 1–4 are computed here; they are not quoted from the sources.

## Depends on

None.

## Proof depends on

None.

## Expansion

*Items 1 and 2.* A heavy-chain combination is an element of the product of three finite sets with $v_H$, $d_H$ and $j_H$ elements, so there are $v_Hd_Hj_H$. Light-chain combinations from the two loci are disjoint sets of sizes $v_\kappa j_\kappa$ and $v_\lambda j_\lambda$, so they add. A pairing is an element of the product of the two sets, so there are $HL$.

*Item 3.* All factors are positive integers. Raising $v_H$ by one raises $H$ by $d_Hj_H\ge1$; the other cases are the same.

*Item 4.* $38\cdot23\cdot6=5{,}244$, $46\cdot23\cdot6=6{,}348$, $31\cdot5=155$, $35\cdot5=175$, $5{,}244\cdot155=812{,}820$ and $6{,}348\cdot175=1{,}110{,}900$; by item 3 the counts for gene numbers in between lie between these.

## Sources

- M.-P. Lefranc and G. Lefranc, *Immunoglobulins or antibodies: IMGT® bridging genes, structures and functions*, Biomedicines 8(9) (2020) 319, <https://doi.org/10.3390/biomedicines8090319>: Section 2.5 (diversity from combinatorial diversity, V-J and V-D-J junctional diversity, somatic hypermutations and the pairing of heavy and light variable domains; the potential repertoire from combinatorial diversity depends on the number of V, D and J genes and their functionality); the potential genomic IGH repertoire per haploid genome, 38 to 46 functional IGHV genes, 23 IGHD and 6 IGHJ; the potential genomic IGK repertoire, 31–35 functional IGKV genes and the five IGKJ genes; the IGL repertoire, 29–33 functional IGLV genes.
- K. J. L. Jackson, M. J. Kidd, Y. Wang and A. M. Collins, *The shape of the lymphocyte receptor repertoire: lessons from the B cell receptor*, Frontiers in Immunology 4 (2013) 263, <https://doi.org/10.3389/fimmu.2013.00263>, section "Biases in combinatorial diversity and the shaping of the repertoire": combinatorial diversity is usually calculated by simply multiplying together the number of functional V, D and J genes available in the genome; such calculations encourage the view that all genes are equal and all combinations equally likely, while gene usage is highly biased.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 33, "Regulation of Gene Expression", Section IV.C, "Regulation through variations in DNA".
