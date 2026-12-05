# Universally injective ordinary module maps

Let $R$ be a commutative unital ring. An $R$-linear map $i:A\to B$ is
**universally injective** (or **pure**) if for every $R$-module $N$ the map
$i\otimes_R 1_N:A\otimes_R N\to B\otimes_R N$ is injective.
There is no flatness, finite-generation or finite-presentation premise
on either module or on the tests.

Testing with $N=R$ and applying the right tensor unit gives ordinary
injectivity. Thus a submodule is pure exactly when its inclusion is
universally injective.

## Sources

- [The Stacks Project, Algebra, definition of universal injectivity](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L19617-L19625)

## Depends on

- [Tensor products of modules](../../tensor-products/tensor-product.md)

## Proof depends on

- [The right tensor unit equivalence](../../coherence-and-products/tensor-tests/right-tensor-unit.md)
