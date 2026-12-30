# Two self-dual matroids with no packing-covering partition, as a statement to prove

Let $D$ be the disjoint union over $m\ge0$ of the Boolean functions on $m$ bits and $E=\mathbb Z\times D$. Show that the set $E$ is countably infinite and admits matroids $M_0,M_1$, both with ground set $E$ and $M_i^*=M_i$, such that no union of one independent set from each matroid is $E$, and such that no disjoint partition $E=P\sqcup C$ has both of the following: disjoint sets $S_i\subseteq P$ spanning the restrictions $M_i|P$; and sets $I_i\subseteq C$ independent in $(M_i^*|C)^*$ with $I_0\cup I_1=C$. The latter is contraction onto the retained set $C$.

## Expansion

Statement prerequisites:

- [Packing and covering](infinite-matroid-packing-covering.md)
- Infinite matroid duality and restriction, spanning and independent sets, and packing/covering on complementary parts.

## Proof outline

Give the infinite construction and its self-duality separately from the two negative assertions. Compare the contraction convention with the pinned Mathlib API and do not assume finitarity.

- Construction of the self-dual pair, failure of full independent covering, and exclusion of every packing/covering partition.

## Sources

- OpenAI, [scope note of the challenge](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/185.md).
- N. Bowler and J. Carmesin, *Matroid intersection, base packing and base covering for infinite matroids*, [arXiv:1202.3409v2](https://arxiv.org/abs/1202.3409v2) (2012), Conjecture 1.2, p. 3, the packing/covering conjecture: "For any family of matroids $(M_k \mid k \in K)$ on the same ground set $E$, the ground set admits a partition $E = P \,\dot\cup\, C$ such that $(M_k \restriction P \mid k \in K)$ has a packing and $(M_k.C \mid k \in K)$ has a covering."
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
