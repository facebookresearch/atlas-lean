# Extending homomorphisms from a ring to its perfect closure

Let $R$ be a commutative ring with identity of prime characteristic $p$. Let $T$ be a commutative semiring with identity of characteristic $p$ in which $F_T:t\mapsto t^p$ is bijective. Denote by $\iota:R\to R^{\mathrm{pf}}$ the stage-zero map. There is a bijection between unital homomorphisms $u:R\to T$ and unital homomorphisms $\widetilde u:R^{\mathrm{pf}}\to T$. The map corresponding to $u$ takes a class from stage $n$ to

$$
 \widetilde u([n,a])=(F_T^{-1})^n(u(a)).
$$

The inverse correspondence sends $v$ to $v\circ\iota$. Thus the extension is unique once its restriction to $R$ is specified.

## Related results

- [Maps into a perfect field extend uniquely across a purely inseparable extension](https://github.com/facebookresearch/atlas-lean/blob/d29070791b14256d379fbbebeb4f049b7d76d3c1/graph/roadmap/FieldTheory/extensions-and-closure/purely-inseparable-extensions-basics/extension-to-perfect-targets.md)

## Sources

- A. Bertapelle and C. D. González-Avilés, [*On the perfection of schemes*](https://arxiv.org/pdf/1611.02060v1), arXiv:1611.02060v1 (7 November 2016), §4, (4.1)–(4.3), p. 11, for the extension and restriction bijections for perfect target rings, and (4.7), p. 12, for the stage description. The pinned declaration is formulated for a perfect commutative semiring as target.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PerfectClosure.lift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PerfectClosure.lean#L424 "PerfectClosure.lift").
