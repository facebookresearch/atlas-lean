# A function on a nonempty set has a left inverse if and only if it is injective

Let $f\colon A \to B$ be a function, where the set $A$ is nonempty. Then $f$ is injective if and only if $f$ has a left inverse, a function $g\colon B \to A$ with $g(f(a)) = a$ for every $a \in A$. A function with a left inverse is injective even when $A$ is empty. The hypothesis is needed for the converse: when $A$ is empty and $B$ is not, the empty function from $A$ to $B$ is injective but has no left inverse, since there is no function from $B$ to $A$.

## Sources

- Herbert B. Enderton, Elements of Set Theory, Academic Press, 1977.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the equivalence under the hypothesis that $A$ is nonempty: `Function.injective_iff_hasLeftInverse`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/Basic.lean#L558-L559.
