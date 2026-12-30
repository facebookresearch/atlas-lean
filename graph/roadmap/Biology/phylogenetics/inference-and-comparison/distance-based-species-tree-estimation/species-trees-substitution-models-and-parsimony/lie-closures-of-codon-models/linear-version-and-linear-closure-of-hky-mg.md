# Linear version and linear closure of HKY-MG

This page counts the parameters of the two linear codon models made from the HKY MG-style codon model, its linear version and its linear closure. These linear models are a possible alternative to multiplicatively closed codon models.

**MG-style codon models.** Let $Q_1,Q_2,Q_3$ be $4\times 4$ nucleotide rate matrices (zero column sums) for the three codon positions and $I$ the $4\times4$ identity. The off-diagonal $(i,j)$ entry of a rate matrix is the rate at which state $j$ changes to state $i$. Independent substitution at the three positions gives the $64\times64$ triplet rate matrix

$$
Q_{\mathrm{triplet}}=Q_1\otimes I\otimes I+I\otimes Q_2\otimes I+I\otimes I\otimes Q_3,
$$

where $\otimes$ is the Kronecker product. It automatically has zero rate for changes requiring two or more nucleotide substitutions. A substitution between codons is synonymous when both codons code for the same amino acid and non-synonymous otherwise, and $\omega$ is the relative rate of non-synonymous to synonymous substitutions. With $G$ the $64\times 64$ matrix carrying $\omega$ for non-synonymous single-nucleotide changes, $1$ for synonymous ones and $0$ for changes to or from stop codons, the **MG-style codon model** is $Q_{\mathrm{codon}}=Q_{\mathrm{triplet}}\circ G$: the entrywise product with diagonal reset to give zero column sums.

The HKY (Hasegawa–Kishino–Yano) matrix has free parameters $\pi_A,\pi_G,\pi_C,\pi_T$ and $\kappa$. Its off-diagonal entry for a change to nucleotide $i$ is $\pi_i$ for a transversion and $\pi_i\kappa$ for a transition (A–G and C–T changes). Taking $Q_1=Q_2=Q_3$ equal to the HKY matrix gives HKY-MG. Its distinct off-diagonal rates are $\pi_i,\pi_i\kappa,\pi_i\omega,\pi_i\kappa\omega$ for $i\in\{\mathrm A,\mathrm G,\mathrm C,\mathrm T\}$.

**Closures.** For a set $\mathcal A\subseteq\mathrm{Mat}_{n\times m}(\mathbb R)$ of real $n\times m$ matrices defined by polynomial constraints on its entries:

- its **linear closure** is the smallest linear subspace containing $\mathcal A$;
- for $B\in\mathcal A$, the tangent space $T_B(\mathcal A)=\operatorname{span}_{\mathbb R}\{A'(0): A(t)\in\mathcal A\ \forall t,\ A(0)=B\}$, taken over smooth paths $A(t)$, is the **linear version** of $\mathcal A$ at $B$. For MG-style codon models, $B$ is the matrix with unit off-diagonal entries at every single-nucleotide change not to or from a stop codon, zero off-diagonal entries elsewhere, and diagonal entries giving zero column sums.

**Proposition.** HKY-MG ($6$ parameters) has a $6$-parameter linear version and a $16$-parameter linear closure.

## Depends on

- [Codon as a triple of nucleotides](../../../../substitution-models/codon-substitution-models-and-dn-ds/codon.md)
- [Codons differing at exactly one position](../../../../substitution-models/codon-substitution-models-and-dn-ds/is-single-change.md)

## Proof depends on

- [Codon as a triple of nucleotides](../../../../substitution-models/codon-substitution-models-and-dn-ds/codon.md)
- [Codons differing at exactly one position](../../../../substitution-models/codon-substitution-models-and-dn-ds/is-single-change.md)
- [Linear versions at the all-ones matrix](linear-versions-at-the-all-ones-matrix.md)

## Remarks

The source's claims beyond the statement above. Since multiplicative closure cannot be achieved at a usable size, the linear closures and linear versions, which have few parameters and admit positive rates, are proposed as the practical alternative for reducing mis-estimation of $\omega$ (Abstract; Section 5).

## Sources

- Julia A. Shore, Jeremy G. Sumner, Barbara R. Holland, "The impracticalities of multiplicatively-closed codon models: a retreat to linear alternatives", Journal of Mathematical Biology 81 (2020), 549–573, <https://doi.org/10.1007/s00285-020-01519-5>. Published version of arXiv:1804.11249, cited next; locators there refer to the arXiv version.
- Julia A. Shore, Jeremy G. Sumner and Barbara R. Holland, "The impracticalities of multiplicatively-closed codon models: a retreat to linear alternatives", arXiv (2018): Abstract; Section 2 (definition of MG-style codon models), Section 3 (definitions of linear closure, tangent space and linear version; the table of linear versions and linear closures), Section 5 (Discussion). <https://doi.org/10.48550/arXiv.1804.11249>
