# A term copy of Q-omega makes the Boolean core not first-order axiomatizable

Let $Q_\omega$ be the [algebra](algebras-of-a-finite-type.md) with carrier $\{a_0, b_0, a_1, b_1, \ldots\} \cup \{0\}$, a constant $0$ and binary operations $\sqcap$ and $\cdot$, where $a \sqcap b = a$ if $a = b$ and $a \sqcap b = 0$ otherwise, and $a \cdot b = b_i$ if $a = a_i$ and $b = b_{i+1}$ for some $i \in \mathbb N$, and $a \cdot b = 0$ otherwise. Two algebras are *term equivalent* if they have the same carrier and the same term operations. A *Boolean topological algebra* is an algebra with a [topology](../../../Topology/topological-spaces/topological-space.md) that is [compact](../../../Topology/topological-spaces/compact-space.md), [Hausdorff](../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md) and totally disconnected, in which every basic operation is [continuous](../../../Topology/topological-spaces/continuous-map.md). Let $\mathcal V$ be a [variety](varieties-of-algebras.md) of a finite type that contains an algebra term equivalent to $Q_\omega$, and let its *Boolean core* be the class of Boolean topological algebras isomorphic to an [inverse limit](../../../Topology/general-topology/inverse-limits-of-topological-spaces/carrier.md) of finite discrete algebras in $\mathcal V$. Then there is no set $S$ of first-order sentences such that a Boolean topological algebra of the type of $\mathcal V$ belongs to the Boolean core exactly when its underlying algebra satisfies $S$.

## Depends on

- [Varieties of algebras](varieties-of-algebras.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Hausdorff space](../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Inverse limit as compatible tuples](../../../Topology/general-topology/inverse-limits-of-topological-spaces/carrier.md)
- [Algebras of a finite type](algebras-of-a-finite-type.md)

## Proof depends on

None.

## Expansion

- Define totally disconnected topological spaces (used without definition in Nurakunov and Stronkowski, Section 2.1).
- Define profinite Boolean topological algebras (Nurakunov and Stronkowski, Section 2.1).
- Define locally finite algebras (Nurakunov and Stronkowski, Section 2.1).
- Define the one-point compactification topology with a condensation point (Nurakunov and Stronkowski, Section 2.1).
- Prove that $Q_\omega$ is subdirectly irreducible and locally finite (stated without proof in Nurakunov and Stronkowski, Section 4).
- Prove that the Boolean core of a variety consists of the profinite Boolean topological algebras whose underlying algebras lie in the variety (used without proof in Nurakunov and Stronkowski, Fact 2.1, citing Clark, Davey, Jackson and Pitkethly, Corollary 2.4).
- Prove that if a locally finite Boolean topological algebra with a constant $0$, whose topology is the one-point compactification with condensation point $0$, has its underlying algebra in $\mathcal V$, lies outside the Boolean core of $\mathcal V$, and every model of its universal theory is a Boolean topological algebra under the one-point compactification with condensation point $0$, then the Boolean core of $\mathcal V$ is not first-order axiomatizable (used without proof in Nurakunov and Stronkowski, Proposition 2.2, citing Clark, Davey, Freese and Jackson, Second Ultraproduct Technique 5.3).
- Prove that an infinite [subdirectly irreducible](subdirectly-irreducible-algebras.md) Boolean topological algebra is not profinite (used without proof in Nurakunov and Stronkowski, proof of Proposition 4.2, citing Clark, Davey, Freese and Jackson, Example 7.7).

## Sources

- Anvar M. Nurakunov and Michał M. Stronkowski, "Profiniteness in finitely generated varieties is undecidable", *The Journal of Symbolic Logic* 83 (2018), no. 4, 1566–1578, doi:10.1017/jsl.2017.89; read as arXiv:1712.09056v1, <https://arxiv.org/abs/1712.09056v1>: Section 2.1, Fact 2.1, Proposition 2.2, the definition of $Q_\omega$ in Section 4, and Proposition 4.2.
