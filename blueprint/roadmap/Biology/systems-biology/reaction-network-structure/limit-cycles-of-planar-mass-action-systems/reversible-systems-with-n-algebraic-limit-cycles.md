# Reversible systems with N algebraic limit cycles

This page concerns two-species chemical reaction networks under mass-action kinetics in which every reaction is reversible. It asks how many algebraic limit cycles such a network can have when the order of its reactions is bounded.

**Setting.** Consider a network of two chemical species $X$ and $Y$ with reactions $\alpha_i X+\beta_i Y \xrightarrow{k_i} \gamma_i X+\delta_i Y$ for $i=1,\dots,m$, where the stoichiometric coefficients $\alpha_i,\beta_i,\gamma_i,\delta_i$ are nonnegative integers and the rate constants $k_i$ are positive real numbers. The *order* of the network is $\max_i(\alpha_i+\beta_i)$. Under mass-action kinetics the concentrations $x(t)$ and $y(t)$ of $X$ and $Y$ satisfy the planar polynomial ODE system $\dot x=\sum_i k_i(\gamma_i-\alpha_i)x^{\alpha_i}y^{\beta_i}$, $\dot y=\sum_i k_i(\delta_i-\beta_i)x^{\alpha_i}y^{\beta_i}$. The network is *reversible* when the reverse of each of its reactions is also one of its reactions. A limit cycle is an isolated closed trajectory of the system, and it is *algebraic* if it is contained in the zero set of a polynomial. $W^a(n)$ denotes the maximal number of algebraic limit cycles of planar reversible mass-action systems of order at most $n$. $\mathbb{N}$ is the set of positive integers.

**Theorem.** For every $N\in\mathbb{N}$ there is a reversible chemical reaction system of order $4N+2$ with $N$ algebraic limit cycles; hence $W^a(4N+2)\ge N$.

## Sources

- G. Craciun, R. Erban, "Planar chemical reaction systems with algebraic and non-algebraic limit cycles", *Journal of Mathematical Biology* 90(6) (2025), 64, Theorem 1, <https://doi.org/10.1007/s00285-025-02221-0> (preprint arXiv:2406.05057).
