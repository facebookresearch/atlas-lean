# Meunier-Woods theorem: non-cooperative (temperature-1) tile assembly is not intrinsically universal

Two-dimensional tile assembly at temperature one, where tiles attach by a single bond without cooperation, is not intrinsically universal and cannot simulate bounded Turing machines in the source's sense.

Let tile assembly systems at temperature $1$ in the plane be as in the abstract tile assembly model, where any tile attaches if one of its glues matches an adjacent tile, and let simulation up to rescaling be as in the intrinsic-universality framework.

**Theorem (Meunier and Woods, 2017).** Under the hypotheses above, there is no temperature-$1$ tile set that simulates, up to rescaling, every temperature-$1$ tile assembly system, and the planar temperature-$1$ model cannot simulate cooperative temperature-$2$ systems or bounded-time Turing machine computations in the source's sense; the key step is a pumping lemma for producible paths:

$$
\text{every sufficiently long path }P\text{ producible in }\mathcal T\ \implies\ P\ \text{is pumpable or fragile}.
$$

Here a path is pumpable if a segment between two positions with the same tile type can be repeated indefinitely, and fragile if it can be blocked by another producible path; the precise length threshold and definitions are those of the source.

## Depends on

- [Doty-Lutz-Patitz-Schweller-Summers-Woods theorem: the abstract tile assembly model is intrinsically universal at temperature 2](doty-et-al-tile-assembly-intrinsically-universal.md)

## Proof depends on

- [Doty-Lutz-Patitz-Schweller-Summers-Woods theorem: the abstract tile assembly model is intrinsically universal at temperature 2](doty-et-al-tile-assembly-intrinsically-universal.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Non-cooperative growth and producible paths in the plane.
2. Pumping lemma: long paths contain pumpable or fragile segments.
3. Consequences for simulation of cooperative systems and bounded computations.
4. Non-universality conclusion.

## Sources

- [P.-E. Meunier and D. Woods, *The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation*, Proceedings of the 49th Annual ACM Symposium on Theory of Computing (2017), 328-341.](https://doi.org/10.1145/3055399.3055446)
