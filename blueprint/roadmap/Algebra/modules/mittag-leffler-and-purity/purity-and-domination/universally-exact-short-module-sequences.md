# Universally exact short module sequences

A sequence $0\to A\xrightarrow{i}B\xrightarrow{q}C\to0$ of ordinary modules
over a commutative unital ring is **universally exact** if it is short exact
and $i$ is universally injective. Equivalently, the sequence obtained by
tensoring it with any module $N$ is short exact.

## Proof sketch

Tensor right exactness preserves exactness at $B\otimes_R N$ and preserves
the last surjection. Universal injectivity supplies the first injection.
Conversely the first injections for all $N$ are the purity condition,
and the test $N=R$ recovers short exactness of the original sequence.

## Sources

- [The Stacks Project, Algebra, universal exactness](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L19617-L19639)

## Depends on

- [Universally injective ordinary module maps](universally-injective-ordinary-module-maps.md)

## Proof depends on

- [Tensoring on the right preserves a right-exact pair](../../../../LinearAlgebra/multilinear-algebra/right-exactness-and-quotients-of-tensor-products/tensor-preserves-right-exact-pairs.md)
- [Tensoring on the right preserves surjections](../../../../LinearAlgebra/multilinear-algebra/right-exactness-and-quotients-of-tensor-products/right-tensor-preserves-surjections.md)
- [The right tensor unit equivalence](../../coherence-and-products/tensor-tests/right-tensor-unit.md)
