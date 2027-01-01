# A Boolean ring as continuous two-valued functions on its spectrum

Let $B$ be a [Boolean ring](boolean-ring.md); the zero ring is allowed. Give $X=\operatorname{Spec}(B)$ the Zariski topology, in which it is [compact and Hausdorff](spectrum-of-a-boolean-ring-is-compact-hausdorff.md), and give the two-element field $\mathbb F_2$ the discrete topology. Let $C(X,\mathbb F_2)$ be the ring of continuous maps $X\to\mathbb F_2$ with pointwise addition and multiplication. For $b\in B$ let

$$
\hat b\colon X\longrightarrow\mathbb F_2,\qquad
\hat b(\mathfrak p)=\begin{cases}0,& b\in\mathfrak p,\\ 1,& b\notin\mathfrak p.\end{cases}
$$

Then $b\mapsto\hat b$ is a ring isomorphism from $B$ onto $C(X,\mathbb F_2)$. The set of ones of $\hat b$ is the basic open set $D(b)$. The map is onto the *continuous* functions; the statement does not say that every function $X\to\mathbb F_2$ is continuous.

## Depends on

- [Boolean ring](boolean-ring.md)
- [Multiplication in a Boolean ring is commutative](commutative-multiplication.md), for the spectrum of $B$ as a commutative ring
- [Prime spectrum and residue fields of a ring](../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/prime-spectrum-of-a-ring.md), for the Zariski topology and the basic opens
- [The prime spectrum of a Boolean ring is compact and Hausdorff](spectrum-of-a-boolean-ring-is-compact-hausdorff.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [A Boolean ring as the ring of clopen subsets of its spectrum](boolean-ring-as-ring-of-clopen-sets.md)
- [Clopen subsets as continuous two-valued functions](clopen-sets-as-two-valued-functions.md)

## Expansion

First compare the statement with Exercise (13.25) of the cited book. The isomorphism is the composite of the two under Proof depends on.

## Related results

- [A Boolean ring is a subdirect product of two-element fields](subdirect-product-of-two-element-fields.md), for the embedding into all functions with values in $\mathbb F_2$, without a topology
- [Stone representation theorem](../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/stone-representation-theorem.md)

## Sources

- Stone’s representation for Boolean rings is posed as an exercise in Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Exercise (13.25), p. 80, with solution p. 207.
