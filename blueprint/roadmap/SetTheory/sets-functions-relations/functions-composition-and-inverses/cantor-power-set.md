# Cantor's theorem: no surjection from a set onto its power set

Let $\alpha$ be a type, in any universe, and let $\mathcal P(\alpha)$ be the type of all subsets of $\alpha$, Lean's `Set α`. No function $f\colon \alpha \to \mathcal P(\alpha)$ is surjective: the diagonal set $\{a \in \alpha : a \notin f(a)\}$ is not $f(a)$ for any $a \in \alpha$. The diagonal argument uses no form of the axiom of choice. The power set here is that of the type the function starts from. For a set $A$ given as a subset of an ambient type $X$, the theorem applies to the type of elements of $A$: its subsets correspond, by taking images under the inclusion of $A$ into $X$, to the subsets of $X$ contained in $A$, the [power set of $A$ within $X$](../power-set.md), so there is no surjection from $A$ onto that family either. A function from $A$ into the subsets of the whole ambient type $X$ is a different map, which the theorem does not concern.

## Sources

- Herbert B. Enderton, Elements of Set Theory, Academic Press, 1977.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the theorem for a type and its subsets: `Function.cantor_surjective`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/Basic.lean#L372-L376.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the correspondence between the subsets contained in a set $S$ and the subsets of the type of elements of $S$: `Equiv.Set.powerset`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/Set.lean#L467-L473.
