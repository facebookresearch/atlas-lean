# Finite patterns and cylinders

For sets $G,A$, a finite set $\Omega\subseteq G$ and a configuration $x:G\to A$, the cylinder is

$$V(x,\Omega)=\{y:G\to A:\ \forall h\in\Omega,\ y(h)=x(h)\}.$$

This is `SymbolicDynamics.FullShift.cylinder Ω x`: it imposes conditions on the finite set $\Omega$ and leaves
all other coordinates free. Neither a group structure nor a topology is needed for this definition.

## Pattern convention for cellular automata

For a countable group $G$ and a finite nonempty alphabet $A$, a *pattern* of support $\Omega$ means simply a
function $p:\Omega\to A$. Write $\mathcal P(G,A)$ for the set of all such patterns, with their finite supports.
The notation $\operatorname{supp}(p)$ names this chosen finite domain, not a set of
nondefault coordinates. Every such pattern extends to a configuration, so it specifies a nonempty cylinder.
This unbundled notation also describes Mathlib's `Pattern`: after choosing a default letter, extend $p$ by that
letter outside $\Omega$; restrict the resulting `config` field to `support` to recover $p$. The default letter is
irrelevant to cylinder membership and is not part of the patterns used below.

Using the [left group action](group-configurations.md), $gp$ has support $g\Omega$ and value
$(gp)(h)=p(g^{-1}h)$. Thus $g(x|_\Omega)=(gx)|_{g\Omega}$ and $gV(x,\Omega)=V(gx,g\Omega)$.
A pattern $p$ *appears* in $X\subseteq A^G$ when $p\in X_{\operatorname{supp}(p)}$, or equivalently when some
$x\in X$ restricts to $p$. For $G=\mathbb Z$, patterns on an interval of length $n$ are words of length $n$.

## Sources

- The mathlib Community, `SymbolicDynamics.FullShift.cylinder`, [Mathlib/Dynamics/SymbolicDynamics/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/SymbolicDynamics/Basic.lean#L179-L221); its `Pattern` encoding is at lines 277–295.
- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §§2.2, 2.5–2.6, for finite-domain patterns and occurrence.
