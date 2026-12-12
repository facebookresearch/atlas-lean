# Homomorphic edit distance and privacy-preserving genomic association testing

Privacy-preserving genomic analytics evaluates Levenshtein edit distance, Pearson $\chi^2$ / Cochran–Armitage GWAS association statistics, and linear genotype imputation models directly on homomorphically encrypted genotypes and sequences without revealing individual DNA data to the cloud.

Genomic datasets consist of sensitive per-individual variant counts $g_{i, j} \in \{0, 1, 2\}$ (minor allele dosage at SNP $j$ for individual $i$), binary or quantitative phenotypes $y_i$, or DNA sequences $S \in \{\mathrm{A}, \mathrm{C}, \mathrm{G}, \mathrm{T}\}^L$.

**Privacy-preserving genomic computation under homomorphic encryption** formulates three core encrypted primitives over BFV/BGV/CKKS ciphertexts:

1. **Encrypted GWAS association statistics:** Given encrypted contingency counts $(n_{00}, n_{01}, n_{02}, n_{10}, n_{11}, n_{12})$ of genotypes in cases and controls, the cloud computes the numerator and denominator of the allelic $\chi^2$ statistic, Cochran–Armitage trend test, or exact/penalized logistic regression score homomorphically in multiplicative depth $O(1)$ (deferring final scalar division to the data owner upon decryption).
2. **Homomorphic edit distance (approximate/exact):** For two strings $x, y$ of length $L$, the Wagner–Fischer dynamic program $D[i, j] = \min(D[i-1, j] + 1,\, D[i, j-1] + 1,\, D[i-1, j-1] + \mathbf{1}[x_i \neq y_j])$ is evaluated over encrypted bit-decomposed entries (or via banded/block-decomposition approximations using homomorphic equality and minimum circuits), keeping the query genome encrypted end-to-end.
3. **Encrypted genotype imputation:** Given encrypted observed tag-SNP dosages $x_{\mathrm{obs}} \in \{0, 1, 2\}^k$ and a plaintext reference-trained linear or logistic model $W$, the cloud evaluates encrypted matrix-vector products $W x_{\mathrm{obs}}$ via SIMD slot packing to output encrypted imputed dosages at untyped target loci.

## Depends on

- [Homomorphic logistic regression via polynomial sigmoid approximation](homomorphic-logistic-regression.md)
- [CKKS ciphertexts and approximate decryption](../../public-key/homomorphic-encryption/approximate-homomorphic-encryption-ckks/ckks-ciphertexts.md)

## Proof depends on

None.

## Sources

- K. Lauter, A. López-Alt, and M. Naehrig, "Private computation on encrypted genomic data", in *LATINCRYPT 2014*, Lecture Notes in Computer Science 8895, Springer, 2015, pp. 3–27, [doi:10.1007/978-3-319-16295-9_1](https://doi.org/10.1007/978-3-319-16295-9_1).
- J. H. Cheon, M. Kim, and K. Lauter, "Homomorphic computation of edit distance", in *Financial Cryptography and Data Security (FC 2015 Workshops)*, LNCS 8976, Springer, 2015, pp. 194–212, [doi:10.1007/978-3-662-48051-9_15](https://doi.org/10.1007/978-3-662-48051-9_15).
- M. Kim, A. O. Harmanci, J.-P. Bossuat, S. Carpov, J. H. Cheon, I. Chillotti, W. Cho, D. Froelicher, N. Gama, M. Georgieva, S. Hong, J.-P. Hubaux, D. Kim, K. Lauter, Y. Ma, L. Ohno-Machado, H. Sofia, Y. Son, Y. Song, J. Troncoso-Pastoriza, and X. Jiang, "Ultrafast homomorphic encryption models enable secure outsourcing of genotype imputation", *Cell Systems* **12** (2021), 1108–1120, [doi:10.1016/j.cels.2021.07.010](https://doi.org/10.1016/j.cels.2021.07.010).
