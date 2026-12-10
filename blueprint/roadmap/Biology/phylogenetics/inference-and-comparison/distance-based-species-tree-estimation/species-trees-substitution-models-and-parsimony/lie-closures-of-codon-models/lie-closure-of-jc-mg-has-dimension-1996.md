# Lie closure of JC-MG has dimension 1996

This page asks how large the smallest Lie algebra of $64\times64$ rate matrices containing the Jukes–Cantor MG-style codon model is. The question is whether a codon model with an $\omega$ parameter can be made multiplicatively closed at a usable size.

**MG-style codon models.** Let $Q_1,Q_2,Q_3$ be $4\times 4$ nucleotide rate matrices (zero column sums) for the three codon positions and $I$ the $4\times4$ identity. The off-diagonal $(i,j)$ entry of a rate matrix is the rate at which state $j$ changes to state $i$. Independent substitution at the three positions gives the $64\times64$ triplet rate matrix

$$
Q_{\mathrm{triplet}}=Q_1\otimes I\otimes I+I\otimes Q_2\otimes I+I\otimes I\otimes Q_3,
$$

where $\otimes$ is the Kronecker product. It automatically has zero rate for changes requiring two or more nucleotide substitutions. A substitution between codons is synonymous when both codons code for the same amino acid and non-synonymous otherwise, and $\omega$ is the relative rate of non-synonymous to synonymous substitutions. With $G$ the $64\times 64$ matrix carrying $\omega$ for non-synonymous single-nucleotide changes, $1$ for synonymous ones and $0$ for changes to or from stop codons, the **MG-style codon model** is $Q_{\mathrm{codon}}=Q_{\mathrm{triplet}}\circ G$: the entrywise product with diagonal reset to give zero column sums. Taking $Q_1=Q_2=Q_3$ equal to the Jukes–Cantor matrix, whose off-diagonal entries all equal one rate $\alpha$, gives JC-MG (rates $\alpha,\alpha\omega$; two parameters).

**Closures.** For a set $\mathcal A\subseteq\mathrm{Mat}_{n\times m}(\mathbb R)$ of real $n\times m$ matrices defined by polynomial constraints on its entries:

- its **linear closure** is the smallest linear subspace containing $\mathcal A$;
- for $B\in\mathcal A$, the tangent space $T_B(\mathcal A)=\operatorname{span}_{\mathbb R}\{A'(0): A(t)\in\mathcal A\ \forall t,\ A(0)=B\}$, taken over smooth paths $A(t)$, is the **linear version** of $\mathcal A$ at $B$. For MG-style codon models, $B$ is the matrix with unit off-diagonal entries at every single-nucleotide change not to or from a stop codon, zero off-diagonal entries elsewhere, and diagonal entries giving zero column sums;
- the **Lie closure** of a linear space of square matrices is the smallest linear space containing it and closed under $[A,B]=AB-BA$. The Lie closure of a model is the Lie closure of its linear closure, which is the smallest matrix Lie algebra containing the model. A model whose rate matrices form a Lie algebra has multiplicatively closed Markov matrices $e^{Qt}$.

Dimensions are dimensions of real linear spaces.

**Theorem.** The Lie closure of JC-MG (whose linear closure and linear version coincide, a 2-dimensional space) has dimension $1996$.

## Depends on

- [Codon as a triple of nucleotides](../../../../substitution-models/codon-substitution-models-and-dn-ds/codon.md)
- [Codons differing at exactly one position](../../../../substitution-models/codon-substitution-models-and-dn-ds/is-single-change.md)

## Proof depends on

- [Codon as a triple of nucleotides](../../../../substitution-models/codon-substitution-models-and-dn-ds/codon.md)
- [Codons differing at exactly one position](../../../../substitution-models/codon-substitution-models-and-dn-ds/is-single-change.md)
- [Linear versions at the all-ones matrix](linear-versions-at-the-all-ones-matrix.md)

## Expansion

Lie closures are computed by repeatedly adding brackets of basis elements that leave the current span until all brackets lie inside it. For the codon models this stabilizes only at thousands of dimensions, and a randomized check (brackets of random rational combinations of the basis) confirmed closure. A two-state toy version of the construction shows the same effect: small departures from full symmetry of the starting space make the Lie closure nearly as large as possible.

## Sources

- Julia A. Shore, Jeremy G. Sumner, Barbara R. Holland, "The impracticalities of multiplicatively-closed codon models: a retreat to linear alternatives", Journal of Mathematical Biology 81 (2020), 549–573, <https://doi.org/10.1007/s00285-020-01519-5>. Published version of arXiv:1804.11249, cited next; locators there refer to the arXiv version.
- Julia A. Shore, Jeremy G. Sumner and Barbara R. Holland, "The impracticalities of multiplicatively-closed codon models: a retreat to linear alternatives", arXiv (2018): Section 3, subsection "Lie closures of codon models". <https://doi.org/10.48550/arXiv.1804.11249>
