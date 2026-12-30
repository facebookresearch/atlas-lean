# Subshift determined by an SFT presentation

Let $S$ be a [finite symmetric generating alphabet](finite-symmetric-generating-alphabet.md) of a group $G$, and let $(A,\mathcal F)$ be an [SFT presentation](sft-presentation.md) over $S$. It determines the [subshift](../../../../TheoryOfComputation/equivalence-of-models/cellular-automata/group-foundations/subshifts-on-groups.md)

$$
X_{(A,\mathcal F)}=\{x\in A^G:\text{no pattern of }\mathcal F\text{ appears in }x\text{ at any }g\in G\},
$$

for the [appearance of a pattern](appearance-of-a-pattern.md) and the product topology on $A^G$, where $A\subset\mathbb N$ is discrete. If $\mathcal F$ is empty, it is the full shift $A^G$. Forbidding only the pattern with empty support gives [the empty subshift](../forbidden-empty-pattern-carrier.md).

## Sources

- N. Carrasco-Vargas, "On a Rice theorem for dynamical properties of SFTs on groups", Archiv der Mathematik 124 (2025), no. 6, 591–603, https://doi.org/10.1007/s00013-025-02125-x; Section 2 of arXiv:2401.10347v3.
