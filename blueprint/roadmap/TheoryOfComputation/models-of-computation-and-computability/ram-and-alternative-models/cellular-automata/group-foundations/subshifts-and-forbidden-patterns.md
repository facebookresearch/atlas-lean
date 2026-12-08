# Every subshift is determined by its forbidden patterns

Let $G$ be a countable group and $A$ a finite nonempty set. For a set $P\subseteq\mathcal P(G,A)$ of
[patterns](finite-patterns-and-cylinders.md), write

$$X(P)=\{x\in A^G:(gx)|_{\operatorname{supp}(p)}\ne p\text{ for all }g\in G\text{ and }p\in P\}.$$

Every [subshift](subshifts-on-groups.md) $X\subseteq A^G$ satisfies $X=X(P_X)$, where $P_X$ is the set of
patterns that do not appear in $X$.

**Proof sketch.** If $x\in X$ then each $gx\in X$, so every restriction $(gx)|_\Omega$ appears in $X$ and
is not in $P_X$. Hence $x\in X(P_X)$. If $x\notin X$, closedness and the cylinder basis give a finite
$\Omega$ such that $V(x,\Omega)$ misses $X$. The pattern $p=x|_\Omega$ does not appear in $X$, so
$p\in P_X$, while $(1_Gx)|_\Omega=p$ shows $x\notin X(P_X)$.

The construction of a subshift from an arbitrary family of forbidden patterns is Mathlib's
`SymbolicDynamics.FullShift.MulSubshift.ofForbidden`; the statement above concerns the converse representation.
A subshift is *of finite type* when it is $X(P)$ for finite $P$. The golden mean subshift, forbidding $11$ on
$\{0,1\}$, and the Ledrappier subshift are examples.

## Expansion

Statement prerequisites:

- [Subshifts over monoids and groups](subshifts-on-groups.md)
- [Finite patterns and cylinders](finite-patterns-and-cylinders.md)

Proof prerequisites:

- [Product topology](../../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §2.6, the two paragraphs after Remark 2.6 and the finite-type examples.
- The mathlib Community, `SymbolicDynamics.FullShift.MulSubshift.ofForbidden`, [Mathlib/Dynamics/SymbolicDynamics/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/SymbolicDynamics/Basic.lean#L555-L578), for the forbidden-pattern construction.
