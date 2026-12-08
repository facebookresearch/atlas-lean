# Directed systems of ordinary modules

Fix a commutative unital ring $R$ and a small directed set $(I,\leq)$: a nonempty
preordered set in which every pair of indices has a common upper bound.
A directed system of ordinary $R$-modules consists of an $R$-module $M_i$ for each
$i\in I$ and $R$-linear maps $u_{ij}:M_i\to M_j$ for $i\leq j$, with
$u_{ii}=\mathrm{id}$ and $u_{jk}u_{ij}=u_{ik}$ for $i\leq j\leq k$.
The scalar ring may be the zero ring, and neither the index set nor any module
is assumed countable.

## Sources

- [Stacks Project, Algebra, definition of a directed module system](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L714-L731)

## Depends on

- [Modules over a semiring](../../module.md)
