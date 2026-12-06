# Tensoring a directed module colimit

Let $(M_i,u_{ij})$ be a directed system of ordinary modules over a commutative
unital ring $R$, and let $Q$ be any $R$-module. In the direct-sum quotient
models of the colimits, the comparison
$\operatorname{colim}_i(M_i\otimes_R Q)\to
(\operatorname{colim}_i M_i)\otimes_R Q$
induced by $\lambda_i\otimes\mathrm{id}_Q$ is an $R$-linear isomorphism.
It sends $[x\otimes q]_i$ to $[x]_i\otimes q$, and is natural in both the
system and $Q$.

## Proof

In the congruence model, apply the simultaneous tensor direct-limit equivalence
with second system constant at $Q$ and all its transitions the identity.
The compatible identity maps induce evaluation of that constant colimit in
$Q$. Any stage inclusion is inverse to evaluation: a common upper stage
identifies the inclusions on each $q$, and the inclusions jointly determine
maps out of the colimit. Use the inverse of the simultaneous equivalence,
followed by evaluation in the second tensor factor. Its stage law gives
exactly the displayed formula; transport back by the quotient comparisons.
The formula on stage pure tensors also gives both naturality squares, since
stage classes generate the colimit and pure tensors generate each stage.

## Sources

- [Stacks Project, Algebra, tensor products commute with colimits](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L1933-L1979)

## Depends on

- [Directed systems of ordinary modules](directed-systems-of-ordinary-modules.md)
- [Direct sum quotient model for module colimits](direct-sum-quotient-model-for-module-colimits.md)
- [Tensor products of modules](../../tensor-products/tensor-product.md)

## Proof depends on

- [Simultaneous tensor direct limits](../../../../LinearAlgebra/multilinear-algebra/simultaneous-tensor-stages-and-directed-limits/direct-limit-diagonal.md)
- [Inverse comparison on stage tensors](../../../../LinearAlgebra/multilinear-algebra/simultaneous-tensor-stages-and-directed-limits/direct-limit-diagonal-symm-of.md)
