# Ramification groups through a common generator

Let $B \subseteq B'$ be discrete valuation rings, with normalized valuations $v_B$ and $v_{B'}$, such that $v_{B'}(b) = v_B(b)$ for every $b \in B$, as for an extension with ramification index $1$. Let a group $G$ act on $B$ and a group $G'$ act on $B'$ by ring automorphisms, and let $\rho \colon G' \to G$ be a homomorphism compatible with the inclusion, $\sigma(b) = \rho(\sigma)(b)$ for $\sigma \in G'$ and $b \in B$. Let $x \in B$ generate $B$ as an algebra over a ring $A$ whose image $G$ fixes, and generate $B'$ as an algebra over a ring $A'$ whose image $G'$ fixes. Then for every $\sigma \in G'$

$$i_{G'}(\sigma) = v_{B'}(\sigma(x) - x) = v_B(\rho(\sigma)(x) - x) = i_G(\rho(\sigma)),$$

and for every integer $i$ the ramification group $G'_i$ of $B'$ at its maximal ideal is $\rho^{-1}(G_i)$; if $\rho$ is surjective, $\rho(G'_i) = G_i$.

Applied to $B = \mathcal{O}_L$ and $B' = \mathcal{O}_{L'}$ for a finite Galois extension $L/K$ and an extension $L'/K'$ with $L \subseteq L'$, $K \subseteq K'$, a restriction isomorphism $\rho \colon \operatorname{Gal}(L'/K') \to \operatorname{Gal}(L/K)$, a common generator $x$ and $e(L'/L) = 1$, it identifies the lower ramification groups of the two extensions.

## Depends on

- [Ramification groups of local fields](../../../../../../discriminants-ramification/ramification-groups-of-local-fields.md), for the groups $G_i$ and $G'_i$

## Proof depends on

- [Ramification groups of local fields](../../../../../../discriminants-ramification/ramification-groups-of-local-fields.md), for $s \in G_i \iff v_B(s(x) - x) \ge i + 1$ when $x$ generates $B$, applied to $B$ and to $B'$; for a discrete valuation ring this is `Ideal.mem_ramificationGroup_maximalIdeal_iff_le_addVal`, or `IsDiscreteValuationRing.le_iG_iff_mem_ramificationGroup` for $i_G$ given by `IsDiscreteValuationRing.iG`

The first equality is the definition of $i_{G'}$; the second holds as $\sigma(x) - x = \rho(\sigma)(x) - x$ lies in $B$, where the two valuations agree.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, proof of Lemma 1.84, p. 33 ("if $x$ generates $\mathcal{O}_L$ as $\mathcal{O}_K$-algebra, then it also
  generates $\mathcal{O}_{L'}$ as $\mathcal{O}_{K'}$-algebra, thus the ramification groups coincide"); §1.3.1, the
  groups $G_i$ and their description through a generator.
