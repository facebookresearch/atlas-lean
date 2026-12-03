# Bargaining profits in an exogenous network

In the [supply-chain economy](supply-chain-economy-and-exogenous-network-equilibrium.md), with aggregate productivity $A$ and feasibility as in [aggregate productivity and endogenous network equilibrium](aggregate-productivity-and-endogenous-network-equilibrium.md), let $G$ be a feasible production network in which every pair $ij \in G$ has positive total bargaining power, $\theta_i + \theta_j > 0$.

For a firm $i$ with $\theta_i > 0$ and $T \subseteq N\setminus\{i\}$, every $R \supseteq T\cup\{i\}$ has $\sum_{k \in R}\theta_k \ge \theta_i > 0$, so the weight

$$\psi_i(T) = \sum_{R \supseteq T\cup\{i\}}\frac{(-1)^{|R|-|T|+1}}{\sum_{k \in R}\theta_k}$$

is well defined.

**Theorem.**

1. There is an exogenous network equilibrium in which every pair in $G$ reaches agreement, and its prices and quantities are generically unique.
2. All input producers price at marginal cost.
3. If $\theta_i > 0$, then $\psi_i(T) \ge 0$ for every $T \subseteq N\setminus\{i\}$, and firm $i$'s equilibrium gross profit is

    $$\pi_i(G) = \theta_i\sum_{T \subseteq N\setminus\{i\}}\psi_i(T)\bigl[A(G|_{T\cup\{i\}}) - A(G|_T)\bigr]L.$$

4. If $\theta_i = 0$, then $\pi_i(G) = 0$, by [firms without bargaining power earn zero gross profit](firms-without-bargaining-power-earn-zero-gross-profit.md), since every partner of $i$ in $G$ has positive bargaining power.
5. The equilibrium allocation is efficient for the network $G$.

## Depends on

- [Supply-chain economy and exogenous network equilibrium](supply-chain-economy-and-exogenous-network-equilibrium.md)
- [Aggregate productivity and endogenous network equilibrium](aggregate-productivity-and-endogenous-network-equilibrium.md)

## Proof depends on

- [Firms without bargaining power earn zero gross profit](firms-without-bargaining-power-earn-zero-gross-profit.md)

## Proof sketch

A proof must:

- show that Nash bargaining over a two-part tariff sets the unit price at the supplier's marginal cost, which maximizes the pair's joint surplus, with the transfer splitting it;
- solve the bargaining equations recursively over subnetworks, from single links upward, using that every disagreement point lies in a network with one fewer link;
- verify that the weighted Myerson-value expression solves the resulting system;
- show $\psi_i(T) \ge 0$ for $\theta_i > 0$. With $S = T\cup\{i\}$ and $\theta(S) = \sum_{k \in S}\theta_k \ge \theta_i > 0$, the function $t \mapsto e^{-t\theta(S)}\prod_{k \notin S}(1 - e^{-t\theta_k})$ is nonnegative, because $\theta_k \ge 0$, and integrable on $[0, \infty)$, because it is at most $e^{-t\theta(S)}$. Expanding the finite product and integrating termwise with $1/c = \int_0^\infty e^{-ct}\,dt$ for $c = \theta(R) > 0$ gives

    $$\psi_i(T) = \int_0^\infty e^{-t\theta(S)}\prod_{k \notin S}(1 - e^{-t\theta_k})\,dt \ge 0,$$

    with the sign matched by $(-1)^{|R|-|T|+1} = (-1)^{|R\setminus S|}$;

- deduce part 5 from marginal-cost pricing and the first welfare theorem.

## Sources

- D. Acemoglu and A. Tahbaz-Salehi, "The macroeconomics of supply chain disruptions", *Review of Economic Studies*, 2025, <https://doi.org/10.1093/restud/rdae038>: Section 3.2, Theorem 1 with equations (6)–(7), and Theorem 2; Examples 1–2; proofs in Appendix A. Locators are to the working paper of October 2023, whose text was read, by PDF page; the published numbering was not checked. Pages 13–15 and 29–36.
