# Universally injective ordinary module maps

Let $R$ be a commutative unital ring. An $R$-linear map $i:A\to B$ is
**universally injective** if for every $R$-module $N$ the map
$i\otimes_R 1_N:A\otimes_R N\to B\otimes_R N$ is injective.
There is no flatness, finite-generation or finite-presentation premise
on either module or on the tests.

For a submodule $A\subseteq B$, $A$ is **pure** in $B$ exactly when its
inclusion is universally injective.

## Sources

- [The Stacks Project, Algebra, definition of universal injectivity](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L19617-L19625)
- S. R. López-Permouth, J. Mastromatteo, Y. Tolooei and B. Üngör, [*Pure-injectivity from a different perspective*](https://doi.org/10.1017/S0017089516000616), *Glasgow Mathematical Journal* **60** (2018), 135–151, §1, p. 136, paragraph defining a pure submodule by the map $i\otimes 1_X$ for every test module.

## Depends on

- [Tensor products of modules](../../tensor-products/tensor-product.md)
