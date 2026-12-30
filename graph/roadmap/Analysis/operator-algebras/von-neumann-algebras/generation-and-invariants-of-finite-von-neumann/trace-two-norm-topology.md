# Trace two-norm topology on the operator-norm unit ball

Let $M$ be a unital von Neumann algebra with a faithful normal tracial state
$\tau$. Write $L^2(M,\tau)$ for the Hilbert space completion of $M$ in the norm
$\|x\|_2=\sqrt{\tau(x^*x)}$. Let $\pi_\tau(x)$ act by left multiplication on
this space, so $\pi_\tau(x)\widehat y=\widehat{xy}$ for $x,y\in M$, where
$\widehat y$ denotes the image of $y$ in the completion.

On $\{x\in M:\|x\|\le 1\}$, with $\|\cdot\|$ the operator norm, the metric
$d_\tau(x,y)=\|x-y\|_2$ induces the strong operator topology of this
representation. That is, its topology is the topology of pointwise norm
convergence of the operators $\pi_\tau(x)$ on $L^2(M,\tau)$.

## Depends on

- [Faithful normal tracial states](faithful-normal-tracial-state.md)
- [GNS completion of the state](../../representations-and-states/universal-representation/state-gnspace.md)
- [Coefficient map into the completion](../../representations-and-states/unitization-comparison/to-gns.md)
- [Left action on coefficient vectors](../../representations-and-states/unitization-comparison/gns-non-unital-star-alg-hom-to-gns.md)

## Proof depends on

- [The cyclic vector in the GNS space](../../representations-and-states/gns-construction/exists-gns-cyclic-vector.md)

## Sources

- Isaac Goldbring, [*The Connes Embedding Problem: A guided tour*](https://arxiv.org/abs/2109.12682v1), Bulletin of the American Mathematical Society 59 (2022), 503–560. In arXiv:2109.12682v1, §3.4, pp. 17–18, see the GNS construction and the paragraph on the representation of a trace on p. 18; p. 55 gives the metric on the unit ball.
- Adrian Ioana, [*Von Neumann Algebras*](https://mathweb.ucsd.edu/~aioana/von%20Neumann%20algebras.pdf), UC San Diego graduate lecture notes, Winter 2019, §10.2, p. 23, before Remark 10.8 (two-norm and left action).
