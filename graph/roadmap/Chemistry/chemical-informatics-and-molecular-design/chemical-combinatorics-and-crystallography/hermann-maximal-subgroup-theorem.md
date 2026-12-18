# Hermann Maximal Subgroup Theorem for Space Groups

Every maximal subgroup of a space group either keeps all translations and reduces the point group, or keeps the point group and passes to a sublattice; every subgroup is reached by one such step of each kind.

Let $G\leq\mathrm{Isom}(\mathbb{R}^n)$ be a crystallographic group with translation subgroup $T$ and linear-part homomorphism $r\colon G\to O(n)$. A subgroup $H\leq G$ is translationengleiche (a t-subgroup) if $H\supseteq T$, and klassengleiche (a k-subgroup) if $HT=G$, equivalently $r(H)=r(G)$. For an arbitrary subgroup $H\leq G$ put $M=HT$, which is a subgroup because $T$ is normal.

**Theorem.**

1. For every subgroup $H\leq G$, the group $M=HT$ satisfies $H\leq M\leq G$, $M$ is a t-subgroup of $G$, and $H$ is a k-subgroup of $M$ (with respect to the translation subgroup $T$ of $M$). If $H$ has finite index, then $[G:H]=[G:M]\,[M:H]$ with $[G:M]=[r(G):r(H)]$ and $[M:H]=[T:H\cap T]$.
2. Every maximal subgroup $H$ of $G$ has finite index and is either a t-subgroup or a k-subgroup of $G$, and not both.

## Context

Hermann's theorem organizes group-subgroup relations of space groups into chains of translationengleiche and klassengleiche steps, the basis of Barnighausen trees used to relate crystal structures, follow symmetry reduction in phase transitions and tabulate maximal subgroups in the International Tables.

## Depends on

- [Bieberbach First Theorem on Crystallographic Groups](bieberbach-first-theorem.md)

## Proof depends on

- [Bieberbach First Theorem on Crystallographic Groups](bieberbach-first-theorem.md)

## Expansion

Part 1 is elementary: $M=HT$ contains $T$, and $r(H)=r(HT)$ because $T=\ker r$, so $HT$ coincides with $H$ times the translations of $M$; the index formula follows from $M/T\cong r(H)$ and $H/(H\cap T)\cong HT/T$. For part 2, maximality and $H\leq HT\leq G$ force $HT=H$ or $HT=G$. To see finite index in the second case, suppose $H\cap T$ had infinite index in $T$; since $H$ normalizes the sublattice $pT$ for a prime $p$, the group $H(H\cap T+pT)$ would be a proper subgroup strictly containing $H$, contradicting maximality, so $H\cap T$ has finite index in the lattice $T$ supplied by Bieberbach's theorem. Both properties together would give $H=G$. Prerequisites are the Bieberbach structure theorem, index computations for products with normal subgroups, and the lemma that subgroups of finite index in a lattice contain $pT$-type sublattices.

## Sources

- [C. Hermann, Zur systematischen Strukturtheorie IV: Untergruppen, Zeitschrift fuer Kristallographie 69 (1929) 533-555](https://doi.org/10.1524/zkri.1929.69.1.533)
