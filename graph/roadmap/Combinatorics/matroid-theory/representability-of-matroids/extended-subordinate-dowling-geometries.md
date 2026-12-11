# Extended subordinate families of partial Dowling geometries

Different generator symbols can represent the same group element. The extended family allows for those identifications without identifying the marked generator with the identity symbol.

Let $P=\langle S\mid R\rangle$ be a finite symmetric triangular presentation with identity symbol $e$, and mark $s\in S$. For an equivalence relation $\sim$ on the **symbols** in $S$, form $P_{\sim}=\langle S/{\sim}\mid R/{\sim}\rangle$ by replacing each letter of each relator by its equivalence class. The *extended subordinate set* of $(P,s)$ is the union

$$
\mathcal E(P,s)=\bigcup_{\substack{\sim\ \text{on } S\\ [s]\ne[e]}}\mathcal M_{S/{\sim},\,R/{\sim}},
$$

where each term is the [subordinate family](subordinate-dowling-geometries.md) of $P_{\sim}$. The union uses **all** equivalence relations keeping the two symbols apart, not just the relation of equality in the presented group. Enumerating these identifications requires no test of equality in the presented group. If $s$ is the symbol $e$ itself, the union is empty.

## Depends on

- [Subordinate families of partial Dowling geometries](subordinate-dowling-geometries.md)
- [Equivalence relations](../../../Order/ordered-sets/equivalence-relation.md)

## Proof depends on

None.

## Sources

- Lukas Kühne and Geva Yashfe, “On entropic and almost multilinear representability of matroids,” *Duke Mathematical Journal* 175 (2026), no. 8, 1363–1451, [doi:10.1215/00127094-2025-0047](https://doi.org/10.1215/00127094-2025-0047). See Lemma 9.14 and [Definition 9.15 of arXiv:2206.03465v3](https://arxiv.org/html/2206.03465v3#S9.Thmtheorem15), and the proof of Corollary 9.18.
