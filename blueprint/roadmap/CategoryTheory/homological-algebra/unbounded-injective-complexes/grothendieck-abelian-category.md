# Grothendieck abelian categories

Let $C$ be an abelian category and fix a universe $\mathcal U$.
The Grothendieck condition relative to $\mathcal U$ consists of these properties:

- every hom set of $C$ is small relative to $\mathcal U$;
- filtered colimits indexed by categories of size $\mathcal U$ exist;
- those filtered colimits are exact, the condition AB5;
- there is a separator $G$, meaning that the functor $\operatorname{Hom}(G,-)$ is faithful.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [CategoryTheory.IsGrothendieckAbelian](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/GrothendieckCategory/Basic.lean#L58-L74), the relative-universe class and its four fields.
