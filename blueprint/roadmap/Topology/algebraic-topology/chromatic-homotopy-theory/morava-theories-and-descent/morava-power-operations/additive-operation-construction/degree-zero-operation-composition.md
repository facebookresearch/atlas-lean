# The right-action product and weights of operations

For $f,g\in P$, let $F_f,F_g:T(E_*)\to T(E_*)$ be the free
$T$-algebra endomorphisms with those generator images. Define the product
$fg$ using $F_f\circ F_g$. Its generator is the composite

$$
E_*\xrightarrow{\widetilde g}T(E_*)
\xrightarrow{T\widetilde f}TT(E_*)\xrightarrow{\mu}T(E_*).
$$

The right action on a $T$-algebra satisfies
$x\cdot(fg)=(x\cdot f)\cdot g$: the corresponding natural operation
applies $g$ after $f$. For arbitrary operations the product is additive
in the second factor,

$$f(g+h)=fg+fh.$$

On the subset $\Gamma$ of additive operations it is additive in both
factors and defines the associative ring product compatible with right
$\Gamma$-modules. Weight-$a$ and weight-$b$ operations have product of
weight $ab$.

## Proof sketch

Under the free-algebra adjunction the generator image of
$F_f\circ F_g$ is $\mu T(\widetilde f)\widetilde g$. An element
$x$ is a map $b:T(E_*)\to B$, and its right action is precomposition;
thus $bF_fF_g$ is the stated iterated action. The map
$\mu T(\widetilde f)$ is $E_*$-linear, proving additivity in the second
factor. If $g$ is additive, its primitive identity also splits
substitution of $f+h$, giving additivity in the first factor on
$\Gamma$. Associativity and the unit follow from free-endomorphism
composition. The weight comparison uses $T_bT_a\to T_{ba}$.

## Depends on

- [Natural degree-zero operations on T-algebras](degree-zero-natural-operation.md)
- [The weight laws of the power-approximation monad](../algebraic-approximation/power-approximation-weight-laws.md)
- [The monad structure on algebraic power approximation](../algebraic-approximation/algebraic-approximation-monad-structure.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, §6.1, p. 354, the displayed $\mu T(\widetilde f)\widetilde g$ formula; §5.2, pp. 351–352, for the right-module convention. This states the free-endomorphism product. The natural-endomorphism product has the opposite order under the representing-object correspondence.
