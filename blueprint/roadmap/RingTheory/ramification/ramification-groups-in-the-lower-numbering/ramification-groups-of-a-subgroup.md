# Ramification groups of a subgroup

Let a group $G$ act on a commutative ring $B$ by ring automorphisms, $P$ an ideal of $B$, $H$ a subgroup of $G$ acting
on $B$ by restriction, and $G_i$ and $H_i$ the ramification groups of $G$ and of $H$ at $P$, as on
[Ramification groups of a finite Galois extension of local fields](../ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md).
Then for every integer $i$ the image of $H_i$ in $G$ is

$$H_i = G_i \cap H.$$

For a finite Galois extension $L/K$ of complete discretely valued fields whose residue fields are perfect of
characteristic $p > 0$, $G = \operatorname{Gal}(L/K)$, $B = \mathcal{O}_L$, $P = \mathfrak{m}_L$ and $K' = L^H$, the
groups $H_i$ are the ramification groups of $L/K'$, and this is Fontaine–Ouyang's $H_i = G_i \cap H$. The same
statement inside $H$ is `Ideal.ramificationGroup_subgroup`. For $i \ge 0$ the ramification groups of the inertia
subgroup $G_0$ are those of $G$ (`Ideal.map_ramificationGroup_ramificationGroup_zero`), so that the groups $G_i$,
$i \ge 0$, of $L/K$ are those of $L/L_0$; and a generator of $\mathcal{O}_L$ as an $\mathcal{O}_K$-algebra also
generates it as an $\mathcal{O}_{K'}$-algebra (`Algebra.adjoin_eq_top_of_isScalarTower`).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.1, p. 22, Remark 1.61; §1.3.3, p. 25, Proposition 1.67 ($H_i = G_i \cap H$).
