# Cubical functors of two variables

For strict two-categories $A,B,C$, a cubical functor $A\times B→C$ is a strictly unitary pseudofunctor $F$ with the following property. For each composable pair $(f_1,f_2)$ followed by $(g_1,g_2)$, if $f_1$ is an identity **or** $g_2$ is an identity, then

$$
F(g_1∘f_1,g_2∘f_2)=F(g_1,g_2)∘F(f_1,f_2)
$$

and the specified comparison is the identity isomorphism under this equality. No such identity is required for a general pair.

## Depends on

- [Strict bicategory](../bicategorical-prerequisites/strict-bicategories.md)
- [Products of bicategories: definition](../../products-of-bicategories/statement.md)
- [Strictly unitary pseudofunctors](../../strictly-unitary-pseudofunctors/statement.md)

## References

- John Bourke and Nick Gurski, [*The Gray tensor product via factorisation*](https://arxiv.org/pdf/1508.07789v2), *Applied Categorical Structures* 25 (2017), 603–624, arXiv:1508.07789v2, Definition 3.6, p. 17.
