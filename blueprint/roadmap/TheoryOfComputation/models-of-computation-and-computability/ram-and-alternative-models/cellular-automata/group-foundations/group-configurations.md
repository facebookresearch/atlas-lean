# Configurations and translation shifts

Let $G$ be a monoid and $A$ a set. A configuration is a function $x:G\to A$. The translation shift is

$$\operatorname{mulShift}(g,x)(h)=x(gh).$$

This is the definition `SymbolicDynamics.FullShift.mulShift`. Its composition law is
$\operatorname{mulShift}(g_1g_2,x)=\operatorname{mulShift}(g_2,\operatorname{mulShift}(g_1,x))$.

## Group-action convention for cellular automata

For the cellular-automaton results, $G$ is a countable group and $A$ is a finite nonempty alphabet. The notation
$gx$ means the left action obtained by substituting $g^{-1}$ into the translation shift:

$$(gx)(h)=\operatorname{mulShift}(g^{-1},x)(h)=x(g^{-1}h).$$

Thus $1_Gx=x$, $(g_1g_2)x=g_1(g_2x)$, and $(g^{-1}x)(s)=x(gs)$. This last expression is the one read by
[cellular automata](cellular-automata-on-groups.md) around the cell $g$. Conditions quantified over every group
element, such as invariance or equivariance, agree in the two conventions because inversion permutes $G$.
For $G=\mathbb Z^d$, the action of $-\vec e_i$ is the shift $\sigma_i$ of the [lattice chapter](../part-01/cellular-automata-on-z-d.md).

For $V\subseteq G$, write $x|_V$ for restriction and $X_V=\{x|_V:x\in X\}$ for the restrictions of a set of
configurations. The *prodiscrete topology* on $A^G$ is the product topology with each alphabet factor discrete.

## Sources

- The mathlib Community, `SymbolicDynamics.FullShift.mulShift`, `mulShift_one` and `mulShift_mul`, [Mathlib/Dynamics/SymbolicDynamics/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/SymbolicDynamics/Basic.lean#L118-L175).
- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §§2.2–2.4, for restrictions, the prodiscrete topology and the left-action convention.
