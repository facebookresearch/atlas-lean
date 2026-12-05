# Minkowski–Weyl generation of pointed metabolic flux cones

Every steady-state flux vector in a pointed irreversible metabolic flux cone $C = \{v \in \mathbb{R}_{\ge 0}^r : S v = 0\}$ is a finite nonnegative linear combination of extreme rays, which coincide with the elementary flux modes of the split irreversible network.

**Setting.** Let $S \in \mathbb{R}^{m \times r}$ be the stoichiometric matrix of a split irreversible metabolic network (each reversible reaction replaced by its forward and reverse irreversible reactions), and let

$$C = \{v \in \mathbb{R}^r : S v = 0,\ v \ge 0\}$$

be its steady-state **flux cone**. Because $C \subseteq \mathbb{R}_{\ge 0}^r$, $C$ is a closed polyhedral cone that is **pointed** ($C \cap (-C) = \{0\}$).

**Theorem (Minkowski–Weyl conical generation).**

1. **Finite conical generating set:** There exist finitely many nonzero extreme-ray representatives $e^{(1)}, \dots, e^{(K)} \in C$ (unique up to positive scalar multiplication, with $K = 0$ if $C = \{0\}$) such that

$$C = \operatorname{cone}\!\left\{e^{(1)}, \dots, e^{(K)}\right\} = \left\{\sum_{k=1}^K \alpha_k\, e^{(k)} : \alpha_1, \dots, \alpha_K \ge 0\right\}.$$

2. **Carathéodory support-conformal bound:** Every $v \in C$ can be written as a nonnegative linear combination of at most $\dim(C) \le r - \operatorname{rank}(S)$ extreme rays whose supports are contained in $\operatorname{supp}(v)$. Combining this with the identification of extreme rays of $C$ as elementary flux modes shows that the elementary flux modes form a minimal finite conical generating set of $C$.

## Depends on

- [Flux Cone](../../systems-biology/metabolic-networks/elementary-flux-modes/flux-cone.md)
- [Elementary modes are the extreme rays of the split flux cone](../../systems-biology/metabolic-networks/elementary-flux-modes/elementary-modes-are-extreme-rays-of-the-split-flux-cone.md)
- [Stoichiometric four-subspace decomposition and conservation pools](stoichiometric-subspace-and-conservation-rank-nullity.md)

## Proof depends on

- [Elementary modes are the extreme rays of the split flux cone](../../systems-biology/metabolic-networks/elementary-flux-modes/elementary-modes-are-extreme-rays-of-the-split-flux-cone.md)
- [Stoichiometric four-subspace decomposition and conservation pools](stoichiometric-subspace-and-conservation-rank-nullity.md)

## Sources

- S. Schuster, D. A. Fell, and T. Dandekar, "A general definition of metabolic pathways useful for systematic organization and analysis of complex metabolic networks", *Nature Biotechnology* 18(3) (2000), 326–332. <https://doi.org/10.1038/73786>
- J. Gagneur and S. Klamt, "Computation of elementary modes: a unifying framework and the new binary approach", *BMC Bioinformatics* 5 (2004), 175, Sec. "Background". <https://doi.org/10.1186/1471-2105-5-175>
- G. M. Ziegler, *Lectures on Polytopes*, Springer (1995), Ch. 1, Theorem 1.3 (Minkowski–Weyl theorem for polyhedral cones). <https://doi.org/10.1007/978-1-4613-8431-1>
