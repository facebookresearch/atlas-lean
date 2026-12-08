# Universally exact short module sequences

A sequence $0\to A\xrightarrow{i}B\xrightarrow{q}C\to0$ of ordinary modules
over a commutative unital ring is **universally exact** if it is short exact
and $i$ is universally injective. For a short exact sequence, this is the
**pure-exact** condition: tensoring the sequence with every $R$-module $N$,
using $i\otimes_R 1_N$ and $q\otimes_R 1_N$, gives a short exact sequence.

## Proof sketch

Tensor right exactness preserves exactness at $B\otimes_R N$ and preserves
the last surjection. Universal injectivity supplies the first injection.
Conversely, if every tensored sequence is short exact, its first map is
injective for every $N$. For the original short exact sequence this is
exactly universal exactness.

## Sources

- [The Stacks Project, Algebra, definition of universal exactness](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L19617-L19625)
- [The Stacks Project, Algebra, tensor right exactness for any module](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L1993-L2009)
- S. M. Fakhruddin, [*Pure-injective modules*](https://doi.org/10.1017/S0017089500001853), *Glasgow Mathematical Journal* **14** (1973), no. 2, 120–122, p. 120, first paragraph after the abstract (definition of pure exactness by tensoring with every module).

## Depends on

- [Universally injective ordinary module maps](universally-injective-ordinary-module-maps.md)

## Proof depends on

- [Tensoring on the right preserves a right-exact pair](../../../../LinearAlgebra/multilinear-algebra/right-exactness-and-quotients-of-tensor-products/tensor-preserves-right-exact-pairs.md)
- [Tensoring on the right preserves surjections](../../../../LinearAlgebra/multilinear-algebra/right-exactness-and-quotients-of-tensor-products/right-tensor-preserves-surjections.md)
