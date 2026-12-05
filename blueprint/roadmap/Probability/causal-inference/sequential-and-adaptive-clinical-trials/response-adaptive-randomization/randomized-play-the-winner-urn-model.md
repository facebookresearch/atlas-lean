# Randomized play-the-winner urn model

The Wei–Durham randomized play-the-winner rule is an urn-based response-adaptive allocation design for two-arm binary-outcome trials that updates treatment assignment probabilities after each observed outcome to favor the better-performing arm.

**Definition.** Consider a sequential two-arm trial comparing treatments $A$ and $B$ with success probabilities $p_A, p_B \in [0, 1]$ (failure probabilities $q_A = 1 - p_A$, $q_B = 1 - p_B$), initial urn counts $u_A, u_B > 0$, and reinforcement increment $\beta > 0$ (denoted $\mathrm{RPW}(u_A, u_B, \beta)$). Let $(U_A(n), U_B(n))$ denote the urn composition after $n$ subjects with $(U_A(0), U_B(0)) = (u_A, u_B)$, and let $\mathcal{F}_n = \sigma(T_1, Y_1, \dots, T_n, Y_n)$ be the accrued trial history ($\mathcal{F}_0$ trivial). The **randomized play-the-winner (RPW) urn model** is the adapted sequence $((T_n, Y_n))_{n \ge 1}$ in $\{A, B\} \times \{0, 1\}$ satisfying, for every $n \ge 0$:

**1. (Urn-proportional treatment assignment.)** Conditionally on $\mathcal{F}_n$, subject $n + 1$ is assigned to arm $A$ with probability

$$\mathbb{P}(T_{n+1} = A \mid \mathcal{F}_n) = \frac{U_A(n)}{U_A(n) + U_B(n)}, \qquad \mathbb{P}(T_{n+1} = B \mid \mathcal{F}_n) = \frac{U_B(n)}{U_A(n) + U_B(n)}.$$

**2. (Conditionally independent outcome and urn update.)** Conditionally on $(\mathcal{F}_n, T_{n+1})$, the binary outcome $Y_{n+1} \in \{0, 1\}$ obeys $\mathbb{P}(Y_{n+1} = 1 \mid \mathcal{F}_n, T_{n+1}) = p_{T_{n+1}}$, and the urn adds $\beta$ balls of the assigned type on success ($Y_{n+1} = 1$) or $\beta$ balls of the opposite type on failure ($Y_{n+1} = 0$):

$$U_A(n+1) = U_A(n) + \beta\,\mathbf{1}_{\{T_{n+1}=A, Y_{n+1}=1\}} + \beta\,\mathbf{1}_{\{T_{n+1}=B, Y_{n+1}=0\}},$$

$$U_B(n+1) = U_B(n) + \beta\,\mathbf{1}_{\{T_{n+1}=B, Y_{n+1}=1\}} + \beta\,\mathbf{1}_{\{T_{n+1}=A, Y_{n+1}=0\}}.$$

## Depends on

None.

## Proof depends on

None.

## Sources

- L. J. Wei and S. Durham, "The randomized play-the-winner rule in medical trials", *Journal of the American Statistical Association* 73(364) (1978), 840–843, Section 2, <https://doi.org/10.1080/01621459.1978.10480109>.
- W. F. Rosenberger and J. M. Lachin, *Randomization in Clinical Trials: Theory and Practice*, 2nd ed., Wiley (2016), Chapter 10, <https://doi.org/10.1002/9781118742112>.
