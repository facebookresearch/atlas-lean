# Logarithms of multiplicative data have integral discrepancy on triple overlaps

After refining the open cover for multiplicative Cousin data so that its nonempty pairwise overlaps are simply connected, take holomorphic logarithms $b_{ij}$ of $h_{ij}$ with $b_{ji}=-b_{ij}$. On every connected component of a nonempty triple overlap one has

$$b_{ij}+b_{jk}+b_{ki}=2\pi i\,m_{ijk}$$

for an integer constant on that component. Thus passing to logarithms need not yield additive Cousin data: all of these triple sums would have to vanish, and one cannot in general arrange this merely by choosing different logarithms.

## Depends on

- [Multiplicative Cousin data and holomorphic splittings](multiplicative-difference-data.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [Exponential sheaf sequence and the first Chern class](../../../AlgebraicGeometry/hodge-theory/algebraic-cycles-and-lefschetz/exponential-sheaf-sequence-and-first-chern-class.md): on a simply connected overlap a nowhere-vanishing holomorphic function has a logarithm. Choose opposite logarithms for a reversed pair (and zero for a diagonal pair). The product relation makes the exponential of the triple sum one; a continuous function with values in the discrete lattice $2\pi i\mathbb Z$ is constant on each component.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §4.6, discussion after Proposition 4.6.8, p. 155. For the exact kernel of the ordinary complex exponential, see pinned Mathlib [Complex.exp_eq_one_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L162 "Complex.exp_eq_one_iff").
