# Ramification groups through a common generator

Let $B \to B'$ be a map of discrete valuation rings with $v_{B'}(b) = v_B(b)$ for $b \in B$, let groups $G$ and $G'$ act on $B$ and $B'$ by ring automorphisms, and let $\rho \colon G' \to G$ be a homomorphism with $\sigma(b) = \rho(\sigma)(b)$ for $\sigma \in G'$ and $b \in B$. Let $x \in B$ generate $B$ as an algebra over a ring $A$ whose image $G$ fixes, and generate $B'$ as an algebra over a ring $A'$ whose image $G'$ fixes. Then for every integer $i$ the ramification group $G'_i$ of $B'$ at its maximal ideal is $\rho^{-1}(G_i)$.

On the way, $i_{G'}(\sigma) = i_G(\rho(\sigma))$ for $\sigma \in G'$, computed with the image of $x$ and with $x$ (`IsDiscreteValuationRing.iG_algebraMap`), and $\rho(G'_i) = G_i$ when $\rho$ is surjective (`IsDiscreteValuationRing.map_ramificationGroup_eq_of_algebraMap`).

Applied to $B = \mathcal{O}_L$ and $B' = \mathcal{O}_{L'}$ for a finite Galois extension $L/K$ and an extension $L'/K'$ with $L \subseteq L'$, $K \subseteq K'$, a restriction isomorphism $\rho \colon \operatorname{Gal}(L'/K') \to \operatorname{Gal}(L/K)$, a common generator $x$ and $e(L'/L) = 1$, it identifies the lower ramification groups of the two extensions.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, proof of Lemma 1.84, p. 33 ("if $x$ generates $\mathcal{O}_L$ as $\mathcal{O}_K$-algebra, then it also
  generates $\mathcal{O}_{L'}$ as $\mathcal{O}_{K'}$-algebra, thus the ramification groups coincide"); §1.3.1, the
  groups $G_i$ and their description through a generator.
