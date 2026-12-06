# Direct sum quotient model for module colimits

Let $(M_i,u_{ij})$ be a directed system of ordinary modules over a commutative
unital ring $R$. Put $L=(\bigoplus_i M_i)/H$, where $H$ is the submodule generated
by $\iota_i(x)-\iota_j(u_{ij}x)$ for $i\leq j$ and $x\in M_i$, and write
$\lambda_i$ for the composite of the summand inclusion and the quotient map.
There is a canonical $R$-linear isomorphism from $L$ to the module direct limit
formed by imposing the transition congruence, taking $\lambda_i$ to the
canonical map $\mathrm{of}_i$ at every stage. In particular $L$ with these
inclusions is a colimit.

## Proof

On the direct sum the maps $\mathrm{of}_i$ define a linear map that kills the
displayed generators of $H$, so it descends to $L$. Conversely the maps
$\lambda_i$ are compatible, giving the reverse map by the direct-limit
universal property. Both composites fix all stage inclusions, which determine
a linear map out of either quotient. For a categorical comparison, bundle the
system at a carrier height containing the index and the stage carriers. One
can first lift each stage and conjugate its transitions by the lift
equivalences: those equivalences induce inverse maps on both direct-limit
models, as is seen on each stage. A further common universe lift preserves the
canonical colimit cocone and its stage maps. The subtractions defining $H$
use the additive group structures; the congruence construction does not
require this submodule description for general semimodules.

## Sources

- [Stacks Project, Algebra, direct-sum quotient construction](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L736-L775)
- [Mathlib, transition congruence and direct-limit lift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Colimit/Module.lean#L44-L142)

## Depends on

- [Directed systems of ordinary modules](directed-systems-of-ordinary-modules.md)

## Proof depends on

- [The module direct-limit cocone](../../../categories-of-algebraic-structures/modules/module-direct-limits-as-categorical-colimits/direct-limit-cocone-of-functor-is-colimi.md)
- [Lifting the colimit cocone](../../../categories-of-algebraic-structures/modules/ulift-direct-limit-cocone-is-colimit.md)
