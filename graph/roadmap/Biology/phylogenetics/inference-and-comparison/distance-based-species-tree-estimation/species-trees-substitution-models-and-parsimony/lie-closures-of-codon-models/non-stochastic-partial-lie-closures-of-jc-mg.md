# Non-stochastic partial Lie closures of JC-MG

The full Lie closure of the Jukes–Cantor MG-style codon model is very large. This page asks whether closing it only partly, up to a fixed depth of nested Lie brackets, gives a space of usable size that still contains valid rate matrices.

**MG-style codon models.** Let $Q_1,Q_2,Q_3$ be $4\times 4$ nucleotide rate matrices (zero column sums) for the three codon positions and $I$ the $4\times4$ identity. The off-diagonal $(i,j)$ entry of a rate matrix is the rate at which state $j$ changes to state $i$. Independent substitution at the three positions gives the $64\times64$ triplet rate matrix

$$
Q_{\mathrm{triplet}}=Q_1\otimes I\otimes I+I\otimes Q_2\otimes I+I\otimes I\otimes Q_3,
$$

where $\otimes$ is the Kronecker product. It automatically has zero rate for changes requiring two or more nucleotide substitutions. A substitution between codons is synonymous when both codons code for the same amino acid and non-synonymous otherwise, and $\omega$ is the relative rate of non-synonymous to synonymous substitutions. With $G$ the $64\times 64$ matrix carrying $\omega$ for non-synonymous single-nucleotide changes, $1$ for synonymous ones and $0$ for changes to or from stop codons, the **MG-style codon model** is $Q_{\mathrm{codon}}=Q_{\mathrm{triplet}}\circ G$: the entrywise product with diagonal reset to give zero column sums. Taking $Q_1=Q_2=Q_3$ equal to the Jukes–Cantor matrix, whose off-diagonal entries all equal one rate $\alpha$, gives JC-MG (rates $\alpha,\alpha\omega$; two parameters).

**Closures.** The **linear closure** of a set of matrices defined by polynomial constraints on its entries is the smallest linear subspace containing it. The **Lie closure** of a linear space of square matrices is the smallest linear space containing it and closed under $[A,B]=AB-BA$. The Lie closure of a model is built by starting from a basis of its linear closure and repeatedly adding Lie brackets of basis elements that lie outside the current span.

**Partial Lie closures.** The **generation** of an element built in this way is the number of Lie brackets needed to build it from elements of the linear closure, plus one. For example, $[A_1,[[A_2,A_3],A_1]]$ with $A_1,A_2,A_3$ in the linear closure has generation $4$. The **partial Lie closure up to generation $k$** is the span obtained when only elements of generation up to $k$ are added. It is **non-trivial** when it is bigger than the linear closure, so that elements outside the linear closure can carry non-zero coefficients. A zero column sum matrix is **stochastic** when its off-diagonal entries are non-negative. A stochastic matrix in a partial Lie closure is non-trivial when it has a non-zero coefficient on some element outside the linear closure. Dimensions are dimensions of real linear spaces.

**Theorem.** Any non-trivial partial Lie closure of JC-MG of dimension below $227$ (closing up to generation $10$ of nested brackets) contains no non-trivial stochastic matrices, i.e. its extra directions force negative off-diagonal rates.

## Depends on

- [Codon as a triple of nucleotides](../../../../substitution-models/codon-substitution-models-and-dn-ds/codon.md)
- [Codons differing at exactly one position](../../../../substitution-models/codon-substitution-models-and-dn-ds/is-single-change.md)

## Proof depends on

- [Codon as a triple of nucleotides](../../../../substitution-models/codon-substitution-models-and-dn-ds/codon.md)
- [Codons differing at exactly one position](../../../../substitution-models/codon-substitution-models-and-dn-ds/is-single-change.md)

## Sources

- Julia A. Shore, Jeremy G. Sumner, Barbara R. Holland, "The impracticalities of multiplicatively-closed codon models: a retreat to linear alternatives", Journal of Mathematical Biology 81 (2020), 549–573, <https://doi.org/10.1007/s00285-020-01519-5>. Published version of arXiv:1804.11249, cited next; locators there refer to the arXiv version.
- Julia A. Shore, Jeremy G. Sumner and Barbara R. Holland, "The impracticalities of multiplicatively-closed codon models: a retreat to linear alternatives", arXiv (2018): Section 2 (definition of MG-style codon models), Section 3, subsection "Further analysis: partial Lie closures". <https://doi.org/10.48550/arXiv.1804.11249>
