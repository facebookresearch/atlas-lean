# Embeddability of amalgams of finite rings is undecidable

No algorithm decides whether an amalgam of finite rings, finitely many finite rings sharing a common subring, embeds in some ring, or in some finite ring; the same holds for weak embeddings. Every amalgam of finite groups, by contrast, embeds in a finite group.

A *ring amalgam* $[S_i ; U ; \phi_i]$, $i \in I$ with $I$ finite, consists of rings $S_i$, a ring $U$ (the *core*) and injective homomorphisms $\phi_i \colon U \to S_i$; it is *finite* when $I$ and all the rings are finite, and it is given by the operation tables and the maps. An *embedding* of the amalgam in a ring $T$ is a family of injective homomorphisms $\nu_i \colon S_i \to T$ such that for $s \in S_i$ and $t \in S_j$, $\nu_i(s) = \nu_j(t)$ holds exactly when either $i = j$ and $s = t$, or $s = \phi_i(u)$ and $t = \phi_j(u)$ for some $u \in U$. A *weak embedding* only requires injective homomorphisms $\nu_i$ with $\nu_i(\phi_i(u)) = \nu_j(\phi_j(u))$ for all $u \in U$.

**Theorem (Jackson).**

1. There is no algorithm that decides, given a finite ring amalgam, whether it embeds in a ring, and none that decides whether it embeds in a finite ring.
2. The same holds with weak embeddings in place of embeddings.

Conventions: rings are associative and are not required to have an identity element (the proof uses semigroup rings $\mathbb{Z}_2[S]$ of semigroups $S$ without identity); a finite ring amalgam may contain a ring that lies outside a given class, and the source also shows undecidability when the amalgam is restricted to members of the class (the *strong* decision problem) for rings and finite rings. The same statements hold for amalgams of finite semigroups; the source notes that Sapir had obtained Theorem 1.4 earlier by a different method, using Minsky machines.

## Depends on

- [Ring, not necessarily with an identity element](../ring.md)
- [Predicates decidable by a single-tape Turing machine](../../../TheoryOfComputation/turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/single-tape-decidable.md)

## Proof depends on


- [Rank-four extension of a partial group](rank-four-partial-group-extension.md)
- [The semigroup amalgam of a rank-four extension](rank-four-semigroup-amalgam.md)
- [Group embeddings give Brandt semigroup embeddings of rank-four amalgams](group-to-brandt-amalgam-embedding.md)
- [Semigroup rings preserve and reflect amalgam embeddability](semigroup-ring-amalgam-transfer.md)

## Expansion

The linked pages define the rank-four extensions $G_4$ of a finite symmetric partial group $G_1$ and the associated amalgams $A(G_1,G_4)$. An embedding of $G_1$ in a group gives a rank-four extension whose amalgam embeds in a Brandt semigroup, finite when the group is finite. This supplies the forward direction for both ordinary and weak amalgam embeddings. The semigroup-ring transfer supplies the final equivalence between the corresponding semigroup and ring problems, preserving the finite-target restriction.

The reverse direction of Theorem 3.1 remains to be expanded: a weak embedding of some $A(G_1,G_4)$ into a semigroup $T$ yields an embedding of $G_1$ into a group, finite if $T$ is finite. Jackson locates the two relevant sets of images in Green $\mathcal H$-classes of $T$ and applies the rank-two split-system criterion in Lemma 2.6, whose proof is cited rather than given there.

The decision reduction also requires the effective enumeration of all rank-four extensions of a given finite symmetric partial group. Its undecidability input is the pair of results that finite partial-group embeddability is undecidable both in arbitrary groups and in finite groups, cited by Jackson from Kharlampovich and Sapir, Connection 2.2. The passage to finite symmetric partial groups uses the effective list of symmetric extensions of each finite partial group and the fact that a group embedding extends to one of those symmetric extensions in the same group. Neither enumeration nor the partial-group undecidability inputs are supplied by the linked pages.

## Sources

- Marcel Jackson, *The embeddability of ring and semigroup amalgams is undecidable*, Journal of the Australian Mathematical Society (Series A) 69 (2000), no. 2, 272–286, https://doi.org/10.1017/S1446788700002214; read in the open-access copy at https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D288342F249C1862BA58218B423DDFCA/S1446788700002214a.pdf; clause 1 is Theorem 1.4 and clause 2 Theorem 1.5 there, proved from Theorem 3.1 and the reduction from semigroups to rings in Section 1.
