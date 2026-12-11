# Monotonicity of the Rachford–Rice function

For finitely many components with nonnegative feed fractions $z_i$ summing to one and positive equilibrium ratios $K_i$, let $g(\beta) = \sum_i z_i (K_i - 1)/(1 + \beta(K_i - 1))$ for every real $\beta$, a quotient with denominator $0$ being read as $0$. Then $g(0) = \sum_i z_i K_i - 1$ and $g(1) = 1 - \sum_i z_i/K_i$, and at every $\beta \in [0, 1]$ the function $g$ has derivative $g'(\beta) = -\sum_i z_i (K_i - 1)^2/(1 + \beta(K_i - 1))^2$.

If $K_i \ne 1$ for some $i$ with $z_i > 0$, then $g' < 0$ on $[0, 1]$ and $g$ is strictly decreasing on $[0, 1]$; $g$ has a root in $(0, 1)$ if and only if $g(0) > 0$ and $g(1) < 0$, that is, if and only if $\sum_i z_i K_i > 1$ and $\sum_i z_i/K_i > 1$; and $g$ has at most one root in $[0, 1]$.

In every case, $\beta = 0$ is a root if and only if $\sum_i z_i K_i = 1$, and $\beta = 1$ is a root if and only if $\sum_i z_i/K_i = 1$. If $K_i = 1$ for every $i$ with $z_i > 0$, then $g(\beta) = 0$ for every real $\beta$.

## Related topics

- [Flash balance and the Rachford–Rice equation](flash-balance-and-the-rachford-rice-equation.md)

## Sources

- M. Adewumi, *Phase Relations in Reservoir Engineering*, LibreTexts, Section 13.2, the Rachford–Rice objective function, <https://eng.libretexts.org/Bookshelves/Chemical_Engineering/Phase_Relations_in_Reservoir_Engineering_(Adewumi)/13%3A_Elementary_Vapor-Liquid_Equilibrium_II/13.02%3A_Objective_Function_and_Newton-Raphson_Procedure>.
