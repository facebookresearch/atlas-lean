# ILP formulation of (k, R, C)-DataSAIL

This page gives an integer linear program (ILP) for the $(k, R, C)$-DataSAIL problem, which asks for a split of data into $k$ folds with least similarity leakage. It asks when the optima of the ILP match optimal splits, and how large the ILP is.

**Setting.** An instance of the $(k, R, C)$-DataSAIL problem: a finite set $\mathcal D$ of data elements (data points or clusters of them), each with an entity type $t(x) \in [R] = \{1, \dots, R\}$, a cardinality $\kappa(x) \in \mathbb N_{\ge 1}$ and a set of classes $\sigma(x) \subseteq [C]$; a similarity $\mathrm{sim} : \mathcal D \times \mathcal D \to \mathbb R$; split fractions $s_i \in (0, 1)$ with $\sum_{i=1}^{k} s_i = 1$; and tolerances $\epsilon \in [0, 1)$, $\delta \in [0, 1]$. Write $n_r = \sum_{t(x) = r} \kappa(x)$ for the total cardinality of type $r$ and $n_r^c = \sum_{t(x) = r,\ c \in \sigma(x)} \kappa(x)$ for the total cardinality of the elements of type $r$ in class $c$. A split $\pi : \mathcal D \to [k]$ satisfies the size constraints if $\sum_{\pi(x) = i,\ t(x) = r} \kappa(x) \ge (1 - \epsilon)\, s_i\, n_r$ for all folds $i$ and types $r$, and the stratification constraints if $\sum_{\pi(x) = i,\ t(x) = r,\ c \in \sigma(x)} \kappa(x) \ge (1 - \delta)\, s_i\, n_r^c$ for all folds $i$, types $r$ and classes $c$. The goal is a split $\pi : \mathcal D \to [k]$ minimizing the leakage $L(\pi) = \sum_{\{x, x'\}} [\pi(x) \ne \pi(x')]\,\mathrm{sim}(x, x')\,\kappa(x)\kappa(x')$ under the size and stratification constraints, where the sum runs over the unordered pairs $\{x, x'\} \in \binom{\mathcal D}{2}$ and $[\cdot]$ is the Iverson bracket ($1$ if the condition holds, $0$ otherwise).

**ILP.** Use binary variables $\xi_{x,i}$ ($x$ is in fold $i$) and $\zeta_{xx'}$ for unordered pairs ($x$ and $x'$ are in different folds), and write $w_{xx'} = \mathrm{sim}(x, x')\,\kappa(x)\,\kappa(x')$:

$$\min_{\xi, \zeta} \sum_{\{x, x'\} \in \binom{\mathcal D}{2}} w_{xx'}\, \zeta_{xx'}$$

subject to

$$\sum_{i=1}^{k} \xi_{x,i} = 1 \ (x \in \mathcal D), \qquad \sum_{t(x) = r} \kappa(x)\, \xi_{x,i} \ge (1 - \epsilon)\, s_i\, n_r, \qquad \sum_{t(x) = r,\ c \in \sigma(x)} \kappa(x)\, \xi_{x,i} \ge (1 - \delta)\, s_i\, n_r^c,$$

$$\zeta_{xx'} \ge \xi_{x,i} - \xi_{x',i} \quad \text{for all } \{x, x'\} \text{ and } i \in [k], \qquad \xi_{x,i}, \zeta_{xx'} \in \{0, 1\}.$$

The size and stratification constraints hold for all folds $i \in [k]$, types $r \in [R]$ and classes $c \in [C]$. A feasible $\xi$ encodes the split $\pi_\xi$ with $\pi_\xi(x) = i$ for the unique fold $i$ with $\xi_{x,i} = 1$.

The source prints the objective weight of this ILP as $\mathrm{sim}(x, x')$, without the cardinality factors. The weight $w_{xx'}$ used here corrects that objective so that it matches the leakage $L$ defined above, as the source's equivalence argument requires. For elementary data points ($\kappa \equiv 1$) the two weights coincide, so there this ILP is exactly the one the source prints.

**Theorem.** If all similarities are nonnegative, the ILP is equivalent to $(k, R, C)$-DataSAIL: at an optimum $\zeta_{xx'} = [\pi_\xi(x) \ne \pi_\xi(x')]$ for every pair with $w_{xx'} > 0$, so the objective equals $L(\pi_\xi)$, and setting $\zeta$ to the separation indicator on the remaining pairs gives an optimum with $\zeta_{xx'} = [\pi_\xi(x) \ne \pi_\xi(x')]$ for all pairs. It has $O(|\mathcal D| k + |\mathcal D|^2)$ variables and $O(kRC + |\mathcal D|^2 k)$ constraints, hence constant size when $\mathcal D$ is a constant number of clusters.

## Depends on

- [NP-hardness of leakage-minimizing data splitting](np-hardness-of-leakage-minimizing-data-splitting.md)

## Proof depends on

None.

## Expansion

Constraint $\sum_i \xi_{x,i} = 1$ makes $\xi$ encode a map $\pi_\xi$. If $x$ and $x'$ share a fold, every right-hand side $\xi_{x,i} - \xi_{x',i}$ is $0$; otherwise it equals $1$ for the fold containing $x$ but not $x'$. Since the objective has nonnegative coefficients, minimization drives $\zeta_{xx'}$ down to that lower bound, the separation indicator, whenever $w_{xx'} > 0$; for $w_{xx'} = 0$ the value of $\zeta_{xx'}$ does not affect the objective.

## Sources

- R. Joeres, D. B. Blumenthal, O. V. Kalinina, "Data splitting to avoid information leakage with DataSAIL", Nature Communications 16 (2025), Eqs. (12)–(19) in section "An integer linear programming formulation of the (r, R, C)-DataSAIL problem", and the leakage definition and the variable and constraint counts in section "The (k, R, C)-DataSAIL problem", <https://doi.org/10.1038/s41467-025-58606-8>, PMCID PMC11978981.
