# Demand type

In a [many-to-one matching market](many-to-one-matching-stability-and-demand-types.md), let $\mathrm{Ch}_f(S)$ be the most preferred subset of a finite set $S$ of workers for firm $f$. Write $\mathrm{ind}(A)$ for the indicator vector of $A \subseteq W$, which is $1$ at workers in $A$ and $0$ elsewhere. The demand type $D_f \subseteq \{-1,0,1\}^W$ consists of the nonzero vectors

$$
\mathrm{ind}(\mathrm{Ch}_f(S))-\mathrm{ind}(\mathrm{Ch}_f(S'))
$$

over finite sets of workers $S' \subsetneq S \subseteq W$.

## Sources

- Chao Huang, "Stable matching: An integer programming approach", Theoretical Economics 18 (2023), 37–63, Section 2.2, Definition 4. Its difference vectors can have negative entries, as in Example 1. <https://doi.org/10.3982/TE4830>
