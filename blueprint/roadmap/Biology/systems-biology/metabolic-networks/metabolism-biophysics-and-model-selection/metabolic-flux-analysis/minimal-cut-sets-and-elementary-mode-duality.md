# Minimal cut sets and hitting-set duality with elementary flux modes

In a pointed irreversible metabolic flux cone, an inclusion-minimal set of reaction knockouts blocks a target reaction $t$ at steady state if and only if it is a minimal hitting set of the supports of all elementary flux modes carrying nonzero flux through $t$.

**Setting.** Let $C = \{v \in \mathbb{R}_{\ge 0}^r : S v = 0\}$ be the pointed steady-state flux cone of a split irreversible metabolic network with reaction set $R = \{1, \dots, r\}$, finite set of elementary flux modes $\mathcal{E} = \{e^{(1)}, \dots, e^{(K)}\}$, and a fixed target reaction $t \in R$. Let $\mathcal{E}_t = \{e \in \mathcal{E} : e_t > 0\}$ be the set of target-carrying elementary flux modes. A reaction subset $M \subseteq R$ is a **cut set for $t$** if every $v \in C$ with $v_j = 0$ for all $j \in M$ satisfies $v_t = 0$; it is a **minimal cut set (MCS)** if no proper subset of $M$ is a cut set for $t$.

**Theorem (Klamt–Gilles hitting-set duality).**

1. **Cut-set characterization:** A subset $M \subseteq R$ is a cut set for target reaction $t$ if and only if $M \cap \operatorname{supp}(e) \ne \emptyset$ for every elementary flux mode $e \in \mathcal{E}_t$.
2. **Hypergraph transversal duality:** Consequently, $M \subseteq R$ is a minimal cut set for $t$ if and only if $M$ is an inclusion-minimal hitting set (minimal transversal) of the target-mode support hypergraph $\mathcal{H}_t = \{\operatorname{supp}(e) : e \in \mathcal{E}_t\}$.
3. **Farkas dual-cone characterization:** Let $e_t \in \mathbb{R}^r$ be the $t$-th standard basis vector. By Farkas's lemma applied to the linear system $S v = 0$, $v \ge 0$, $v_M = 0$, $e_t^\top v \ge 1$, a subset $M \subseteq R$ is a cut set for $t$ if and only if there exist $u \in \mathbb{R}^m$ and $z \in \mathbb{R}_{\ge 0}^r$ with $\operatorname{supp}(z) \subseteq M$ satisfying the entrywise dual inequality

$$S^\top u + z \ge e_t.$$

Consequently, $M \subseteq R$ is a minimal cut set for $t$ if and only if $M = \operatorname{supp}(z)$ for a solution $(u, z) \in \mathbb{R}^m \times \mathbb{R}_{\ge 0}^r$ of $S^\top u + z \ge e_t$ whose $z$-support is inclusion-minimal (equivalently, the $z$-support of an elementary flux mode with $\lambda > 0$ of the dual homogeneous system $S^\top u + z - s - \lambda e_t = 0$, $z, s, \lambda \ge 0$, whose $z$-support is inclusion-minimal among all such modes; Ballerstein et al. 2012, Sec. 2.2, systems (3)–(4)). This dual system is a sign-restricted variant of Ballerstein et al.'s, in which the block written $z$ here is free in sign; restricting it to $z \ge 0$ is valid for the split irreversible network.

## Depends on

- [Conformal sums of elementary vectors in s-cones](../../conformal-decomposition-into-elementary-vectors/conformal-sums-of-elementary-vectors-in-s-cones.md)
- [Sign vectors determine SM vectors of s-cones](../../conformal-decomposition-into-elementary-vectors/sign-vectors-determine-sm-vectors-of-s-cones.md)
- [Equivalence of SM, swND and cND in s-cones](../../conformal-decomposition-into-elementary-vectors/equivalence-of-sm-swnd-and-cnd-in-s-cones.md)
- [Conformal decomposition in polyhedral cones](../../conformal-decomposition-into-elementary-vectors/conformal-decomposition-in-polyhedral-cones.md)
- [Finitely many cND vectors in a polyhedral cone](../../conformal-decomposition-into-elementary-vectors/finitely-many-cnd-vectors-in-a-polyhedral-cone.md)
- [Orthant characterization of cND vectors](../../conformal-decomposition-into-elementary-vectors/orthant-characterization-of-cnd-vectors.md)
- [Flux Cone](../../elementary-flux-modes/flux-cone.md)
- [Elementary modes are the extreme rays of the split flux cone](../../elementary-flux-modes/elementary-modes-are-extreme-rays-of-the-split-flux-cone.md)

## Proof depends on

- [Conformal sums of elementary vectors in s-cones](../../conformal-decomposition-into-elementary-vectors/conformal-sums-of-elementary-vectors-in-s-cones.md)
- [Sign vectors determine SM vectors of s-cones](../../conformal-decomposition-into-elementary-vectors/sign-vectors-determine-sm-vectors-of-s-cones.md)
- [Equivalence of SM, swND and cND in s-cones](../../conformal-decomposition-into-elementary-vectors/equivalence-of-sm-swnd-and-cnd-in-s-cones.md)
- [Conformal decomposition in polyhedral cones](../../conformal-decomposition-into-elementary-vectors/conformal-decomposition-in-polyhedral-cones.md)
- [Finitely many cND vectors in a polyhedral cone](../../conformal-decomposition-into-elementary-vectors/finitely-many-cnd-vectors-in-a-polyhedral-cone.md)
- [Orthant characterization of cND vectors](../../conformal-decomposition-into-elementary-vectors/orthant-characterization-of-cnd-vectors.md)
- [Elementary modes are the extreme rays of the split flux cone](../../elementary-flux-modes/elementary-modes-are-extreme-rays-of-the-split-flux-cone.md)

## Sources

- S. Klamt and E. D. Gilles, "Minimal cut sets in biochemical reaction networks", *Bioinformatics* 20(2) (2004), 226–234, Sec. 2 (Definitions and Theorem on hitting sets of elementary modes). <https://doi.org/10.1093/bioinformatics/btg395>
- K. Ballerstein, A. von Kamp, S. Klamt, and U.-U. Haus, "Minimal cut sets in a metabolic network are elementary modes in a dual network", *Bioinformatics* 28(3) (2012), 381–387, Sec. 2.2, systems (3)–(4) (with Lemma 1 and Theorem 2, Farkas's lemma). <https://doi.org/10.1093/bioinformatics/btr674>
