# Maximum guarantee and minimum potential

A designer chooses an outcome $\omega$ in a finite set $\Omega$; agents $i = 1, \dots, N$ have utility indices $u_i(\omega, \theta)$ and the designer has $w(\omega, \theta)$, where the state $\theta$ lies in a finite set $\Theta$ with prior $\mu$. Each agent's outside option is normalized to $0$.

An *information structure* $I = (S, \sigma)$ has finite signal sets $S_i$ and a distribution $\sigma$ on $S \times \Theta$ whose marginal on $\Theta$ is $\mu$. A *mechanism* $M = (A, m)$ has finite action sets $A_i$ and an outcome function $m : A \to \Delta(\Omega)$. An action $a_i$ is *participation secure* if

$$
\sum_\omega u_i(\omega, \theta)\, m(\omega \mid a_i, a_{-i}) \ge 0 \quad \text{for all } a_{-i} \text{ and } \theta,
$$

and $M$ is participation secure if every agent has such an action; $\mathcal M^*$ is the set of participation-secure mechanisms, assumed non-empty. The pair $(M, I)$ is a finite Bayesian game with expected payoffs $U_i(M, I, b)$ and designer welfare $W(M, I, b)$ under a strategy profile $b$, and $E(M, I)$ is its non-empty set of Bayes Nash equilibria.

The *guarantee* of $M$ and the *potential* of $I$ are

$$
G(M) = \inf_{I} \inf_{b \in E(M, I)} W(M, I, b), \qquad P(I) = \sup_{M \in \mathcal M^*} \sup_{b \in E(M, I)} W(M, I, b),
$$

and the *maximum guarantee* $\sup_{M \in \mathcal M^*} G(M)$ (MAX-G) and *minimum potential* $\inf_I P(I)$ (MIN-P) are the values of the corresponding programs.

## Depends on

None.

## Proof depends on

None.

## Sources

- Benjamin Brooks and Songzi Du, "On the Structure of Informationally Robust Optimal Mechanisms", Econometrica 92(5) (2024), 1391–1438, doi:10.3982/ECTA20240, Section 2 (pp. 1395–1397).
