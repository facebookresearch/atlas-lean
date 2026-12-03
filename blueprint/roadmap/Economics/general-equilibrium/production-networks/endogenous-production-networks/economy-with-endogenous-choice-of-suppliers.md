# Economy with endogenous choice of suppliers

There are industries $N = \{1, \dots, n\}$, each producing one good. Industry $i$ chooses a set of suppliers $S_i \subseteq N$ and produces

$$Y_i = F_i\bigl(S_i, A_i(S_i), L_i, X_i\bigr)$$

from labor $L_i \ge 0$ and intermediate inputs $X_i = (X_{ij})_{j \in S_i} \ge 0$, where $A_i(S_i)$ is the productivity of the technology that uses the inputs in $S_i$, a vector in $\mathbb{R}^\ell$, and $F_i$ does not depend on $X_{ij}$ for $j \notin S_i$. *Assumption 1*: each $F_i$ is strictly quasi-concave, has constant returns to scale in $(L_i, X_i)$, is increasing and continuous in $A_i(S_i)$, $L_i$ and $X_i$, and strictly increasing in $A_i(S_i)$ when $L_i > 0$ and $X_i > 0$; labor is essential, $F_i(\cdot, \cdot, 0, \cdot) = 0$; and $A_i(\emptyset) > 0$. A representative household supplies one unit of labor inelastically, receives all rebates, and has utility $u(C_1, \dots, C_n)$; *Assumption 2*: $u$ is continuous, differentiable, increasing and strictly quasi-concave, and all goods are normal. The wage is the numeraire, $W = 1$.

Industry $i$ bears a distortion $\mu_i \ge 0$, an ad valorem wedge on its marginal cost, of which a fraction $\lambda_i \in [0,1]$ of the revenue is rebated to the household. At prices $P \in \mathbb{R}^n_{>0}$ the *unit cost* of industry $i$ with suppliers $S_i$ is

$$K_i(S_i, A_i(S_i), P) = \min_{L_i, X_i} \Bigl\{ L_i + \sum_{j \in S_i} P_j X_{ij} : F_i\bigl(S_i, A_i(S_i), L_i, X_i\bigr) = 1 \Bigr\}.$$

An *equilibrium* is a tuple $(P^*, S^*, C^*, L^*, X^*, Y^*)$ such that:

1. (contestability) $P^*_i = (1 + \mu_i)\, K_i(S^*_i, A_i(S^*_i), P^*)$ for every $i$;
2. (consumer maximization) $C^*$ maximizes $u$ subject to $\sum_i P^*_i C_i \le 1 + \sum_i \Lambda^*_i$, where $\Lambda^*_i = \lambda_i \frac{\mu_i}{1+\mu_i} P^*_i Y^*_i$;
3. (cost minimization) $(L^*_i, X^*_i)$ solves the unit-cost problem scaled to output $Y^*_i$, and $S^*_i$ minimizes $K_i(S_i, A_i(S_i), P^*)$ over all $S_i \subseteq N$;
4. (market clearing)

    $$C^*_i + \sum_j X^*_{ji} = \bigl(1 - (1 - \lambda_i)\frac{\mu_i}{1+\mu_i}\bigr) Y^*_i,$$

    $Y^*_i = F_i(S^*_i, A_i(S^*_i), L^*_i, X^*_i)$, and $\sum_j L^*_j = 1$.

The vector $S^* = (S^*_1, \dots, S^*_n)$ is the *equilibrium production network*.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 2.1–2.3 (technology, Assumptions 1 and 2, distortions, the unit cost function (3), technology choice (4), Definition 1), Section 3.1–3.2 (Lemma 1, Theorem 1, Definition 2, Theorem 2) and the discussion of their proofs. The source writes the essentiality of labor in Assumption 1 as $F_i(0, \cdot, \cdot, \cdot) = 0$, with the zero in the first argument, which is the set of suppliers; this page places it in the labor argument, as the source's description of labor as essential requires.
