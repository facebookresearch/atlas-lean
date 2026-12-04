# Bounded-weak continuous dual functionals on Fréchet and strict LF spaces

Let E be Fréchet or strict LF. If a linear u on E′ is continuous for sigma(E′,E) on every strongly bounded subset of E′, then u(f)=f(x) for a unique x∈E.

## Proof sketch

In the Fréchet case the bounded-weak theorem makes ker(u) compact-convergence closed, and compact-dual recovery identifies u with evaluation. In the strict LF case u must eventually vanish on one stage annihilator: otherwise choose f_n annihilating stage n with u(f_n)=1; f_n→0 pointwise, and barrelledness makes this a strongly bounded family, a contradiction. Descend u to E_n′. Lift stage polars via the compact restriction surjection to obtain bounded-weak continuity there, and apply the Fréchet case.

## Depends on

- [Fréchet spaces](../foundations/frechet-space.md)
- [Strict LF spaces](../inductive-limits/strict-lf-space.md)
- [The bounded-convergence operator topology](bounded-convergence-operator-space.md)
- [Weak-star topology on the continuous dual](../../../../../../Topology/topological-modules/weak-star-topology.md)

## Proof depends on

- [The compact-convergence topology is the bounded-weak topology on a Fréchet dual](frechet-dual-bounded-weak-topology.md)
- [The compact-convergence dual of a Fréchet weak dual](frechet-compact-convergence-dual-recovery.md)
- [Lift a stage dual polar through a strict LF restriction](strict-lf-stage-dual-polar-lifting.md)
- [LF spaces are barrelled](../inductive-limits/lf-spaces-are-barrelled.md)
- [Barrelledness and bounded subsets of the weak dual](../barrelled-spaces/weak-dual-boundedness-criterion.md)

## Sources

- Jean Dieudonné and Laurent Schwartz, La dualité dans les espaces (F) et (LF), Annales de l’Institut Fourier 1 (1949), 61–101 — [source edition](https://www.numdam.org/item/AIF_1949__1__61_0.pdf), Theorem6, pp.85–87, all four steps of the proof.
