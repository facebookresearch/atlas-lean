# Discontinuous network effects

Consider an economy with [restricted supplier sets](../endogenous-production-networks/equilibrium-prices-with-restricted-supplier-sets.md) with these features:

- $n \ge 2$ industries, Cobb–Douglas technologies with exponents $\alpha_{ij} > 0$, and no distortions ($\mu_i = 0$);
- industries cannot use their own output: $\mathcal S_i$ is the family of subsets of $N \setminus \{i\}$;
- for some $\epsilon > 0$, the log productivities are $a_i(\emptyset) = 0$ and $a_i(S) = -\epsilon$ for every $i$ and every nonempty $S$.

Fix $\kappa > \max_{i \ne 1} 1/\alpha_{i1}$, and change industry 1's technology to $a'_1(N \setminus \{1\}) = \kappa\epsilon$, leaving every other productivity unchanged.

**Theorem.**

1. Before the change, every equilibrium has the empty network $(\emptyset, \dots, \emptyset)$ and log prices $p = 0$.
2. After the change, every equilibrium has the complete network $S'_i = N \setminus \{i\}$ for every $i$, and log prices

    $$p' = -\bigl(I - \alpha(S')\bigr)^{-1} a'(S') \ll 0,$$

    where

    $$a'(S') = (a'_i(S'_i))_i = (\kappa\epsilon, -\epsilon, \dots, -\epsilon).$$

The change $\kappa\epsilon$ can be arbitrarily small, so an arbitrarily small productivity change moves the equilibrium network from empty to complete.

**Proof.** By [equilibrium prices with restricted supplier sets](../endogenous-production-networks/equilibrium-prices-with-restricted-supplier-sets.md), equilibrium log prices are the unique fixed point of the log price operator, and the supplier sets attain its minima.

1. Before the change,

    $$T_i(p) = \min\bigl(0, \min_{\emptyset \ne S \subseteq N \setminus \{i\}} (\epsilon + \sum_{j \in S} \alpha_{ij} p_j)\bigr).$$

    At $p = 0$, every nonempty set costs $\epsilon > 0$, so $T(0) = 0$, with the minimum attained only by $\emptyset$.

2. After the change, let $T'$ be the log price operator and $p'$ its fixed point.
    - *An upper bound on $p'$.* $T'(0)_1 = \min(0, -\kappa\epsilon, \epsilon) = -\kappa\epsilon$, and $T'(0)_i = \min(0, \epsilon) = 0$ for $i \ne 1$. So $T'(0) \le 0$. By monotonicity, $T'^2(0) \le T'(0)$ and then $T'^3(0) \le T'^2(0)$, so $q = T'^2(0)$ satisfies $T'(q) \le q$, and part 3 of the restricted-sets page gives $p' \le T'^2(0)$. With $T'(0) = (-\kappa\epsilon, 0, \dots, 0)$:
        - for $i \ne 1$, the set $\{1\}$ gives $T'^2(0)_i \le \epsilon - \alpha_{i1}\kappa\epsilon < 0$;
        - for $i = 1$, the set $N \setminus \{1\}$ gives $T'^2(0)_1 \le -\kappa\epsilon$.

        Hence $p' \ll 0$ and $p'_1 \le -\kappa\epsilon$.

    - *Industries $i \ne 1$.* Among nonempty sets, the cost $\epsilon + \sum_{j \in S} \alpha_{ij} p'_j$ strictly decreases when an element is added, because $p'_j < 0$. So $N \setminus \{i\}$ is the unique best nonempty set. Its cost is at most $\epsilon + \alpha_{i1} p'_1 \le \epsilon(1 - \alpha_{i1}\kappa) < 0$, which is below the cost $0$ of $\emptyset$.
    - *Industry 1.* The set $N \setminus \{1\}$ costs $-\kappa\epsilon + \sum_{j \ne 1} \alpha_{1j} p'_j$. Every other nonempty set costs at least $\epsilon + \sum_{j \ne 1} \alpha_{1j} p'_j$, which is larger, and $\emptyset$ costs $0$, which is also larger.
    - *Prices.* So $S'_i = N \setminus \{i\}$ is the unique minimizer for every $i$. Then $p'_i = -a'_i(S'_i) + \sum_{j \ne i} \alpha_{ij} p'_j$, and $p' = -(I - \alpha(S'))^{-1} a'(S')$ by [equilibrium prices under Cobb–Douglas technologies](../endogenous-production-networks/equilibrium-prices-under-cobb-douglas-technologies.md), here with $\mu = 0$. ∎

The source reaches the new equilibrium by iterating the log price operator from the old prices.

## Depends on

- [Equilibrium prices with restricted supplier sets](../endogenous-production-networks/equilibrium-prices-with-restricted-supplier-sets.md)

## Proof depends on

- [Equilibrium prices with restricted supplier sets](../endogenous-production-networks/equilibrium-prices-with-restricted-supplier-sets.md)
- [Equilibrium prices under Cobb–Douglas technologies](../endogenous-production-networks/equilibrium-prices-under-cobb-douglas-technologies.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 4.3, Example 3 and Figure 2, pp. 50–51.
