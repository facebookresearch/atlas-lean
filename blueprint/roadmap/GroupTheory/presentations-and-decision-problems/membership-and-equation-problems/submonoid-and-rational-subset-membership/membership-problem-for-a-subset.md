# Membership problem for a subset of a finitely generated group

For a fixed subset $S$ of a group $G$, the membership predicate for $S$ asks of a signed word over finitely many generator symbols whether the element it represents lies in $S$.

Let $G$ be a group, $n \in \mathbb{N}$, and $\varphi\colon F(n) \to G$ a group homomorphism from the free group on $n$ generators. A signed word on $n$ generator symbols is a finite list of letters $(x, \varepsilon)$ with $x \in \{0, \dots, n-1\}$ and $\varepsilon \in \{\mathrm{true}, \mathrm{false}\}$, where $\mathrm{true}$ stands for the generator $x$ and $\mathrm{false}$ for its inverse. For a subset $S \subseteq G$, the membership predicate for $S$ holds of a signed word $w$ exactly when $\varphi$ maps the element of $F(n)$ represented by $w$ into $S$. The subset $S$ is fixed, not part of the input, and $\varphi$ need not be surjective.

## Remarks

The source's claims beyond the statement above. R. D. Gray, §2 before Theorem 2.4 (arXiv:1902.03822v3): “Let $G$ be a finitely generated group with a finite group generating set $X$. This means that $X \cup X^{-1}$ is a monoid generating set for $G$ and there is a canonical monoid homomorphism $\pi : (X \cup X^{-1})^* \to G$.” “Given a fixed subset $S$ of $G$ the *membership problem for $S$ within $G$* is the decision problem with input a word $w \in (X \cup X^{-1})^*$ and question: $\pi(w) \in S$?”

## Expansion

Statement prerequisites:

- [Group](../../../group-basics/group.md)

## Sources

- R. D. Gray, "Undecidability of the word problem for one-relator inverse monoids via right-angled Artin subgroups of one-relator groups", Inventiones Mathematicae 219 (2020), no. 3, 987–1008, https://doi.org/10.1007/s00222-019-00920-2; arXiv:1902.03822v3 (Section 2, the definitions preceding Theorem 2.4 of arXiv:1902.03822v3).
