# Pareto optimal insurance with several insurers

Let $(\Omega, \mathcal F, P)$ be a probability space, $1 \le p \le \infty$, and let a policyholder with loss $X \in L^p_+(P)$ share it with insurers $i \in S$, a finite set. Each agent $i \in S \cup \{\mathrm{PH}\}$ evaluates risks by a functional $\rho_i : L^p(P) \to \mathbb R$ that is law-invariant, has $\rho_i(0) = 0$ and is translation invariant, $\rho_i(Y + m) = \rho_i(Y) + m$ for $m \in \mathbb R$, and each insurer's functional is nonnegative on nonnegative risks, $\rho_i(Y) \ge 0$ for $Y \in L^p_+(P)$ and $i \in S$. A contract is a pair $(\pi_S, X_S)$ of premiums $\pi_i \ge 0$, $i \in S$, and a risk allocation $X_S = (X_i)_{i \in S \cup \{\mathrm{PH}\}}$ with $X_i \in L^p_+(P)$ and $\sum_{i \in S \cup \{\mathrm{PH}\}} X_i = X$. It is feasible if

$$\rho_i(X_i - \pi_i) \le 0 \ (i \in S), \qquad \rho_{\mathrm{PH}}\Bigl(X_{\mathrm{PH}} + \sum_{i \in S} \pi_i\Bigr) \le \rho_{\mathrm{PH}}(X),$$

and Pareto optimal if it is feasible and no feasible contract makes every agent's evaluation, $\rho_i(X_i - \pi_i)$ for $i \in S$ and $\rho_{\mathrm{PH}}(X_{\mathrm{PH}} + \sum_{i \in S} \pi_i)$, weakly smaller with at least one strict inequality. Then the set of Pareto optimal contracts equals the set of feasible contracts that minimize $\sum_{i \in S \cup \{\mathrm{PH}\}} \rho_i(X_i)$ among feasible contracts.

## Depends on

None. The statement defines the model in full.

## Proof depends on

No proof is written here yet.

## Remarks

The source's Theorem 3.1 assumes law-invariance, $\rho_i(0) = 0$ and translation invariance, and does not assume that each insurer's functional is nonnegative on nonnegative risks. Its proof of the inclusion from Pareto optimality to minimality builds premiums $\hat\pi_i = \rho_i(\tilde X_i) - a_i$, with $a_i \le 0$ the insurer's evaluation under the given contract, and needs them nonnegative; the hypothesis stated above is what makes them so. The source does not prove the statement without it.

## Sources

- V. Asimit and T. J. Boonen, "Insurance with multiple insurers: a game-theoretic approach", *European Journal of Operational Research* 267(2):778–790, 2018, <https://doi.org/10.1016/j.ejor.2017.12.026>, Section 2 (property (P2), law-invariance, $\rho(0) = 0$, feasibility (2.2)), Section 3, the definition of Pareto optimality and Theorem 3.1.
