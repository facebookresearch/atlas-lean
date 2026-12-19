# Coupled SIRS–replicator model of NPI adherence

**Model.** In a population of constant size, $S, I, R = 1 - S - I$ are susceptible, infected and recovered fractions and $x \in [0,1]$ is the fraction adhering to a symmetric non-pharmaceutical intervention (NPI) that multiplies the focal individual's transmission risk by $p \in (0,1)$ for each adhering party in an encounter (by $p^2$ when both adhere), as encoded in the payoffs below. With transmission rate $\beta > 0$, recovery rate $\gamma > 0$, birth and death rate $\mu > 0$, rate of waning immunity $\delta \ge 0$, perceived risk of infection $\xi > 0$ and adherence cost $c > 0$, the payoffs of non-adherers and adherers are

$$\pi_N = -\beta I \xi (1 - x) - p \beta I \xi x, \qquad \pi_A = p\, \pi_N - c,$$

and

$$\begin{aligned}
\dot S &= \mu - b(x)\beta S I - \mu S + \delta(1 - S - I),\\
\dot I &= b(x)\beta S I - (\gamma + \mu) I,\\
\dot x &= x(1 - x)(\pi_A - \pi_N), \qquad b(x) = p x + (1 - x).
\end{aligned}$$

With vaccination, a fraction $q \in [0,1]$ of births is vaccinated and susceptibles are vaccinated at rate $\nu \ge 0$, vaccinated hosts joining $R = 1 - S - I$; the $S$-equation becomes

$$\dot S = \mu(1-q) - b(x)\beta S I - (\mu + \nu) S + \delta(1 - S - I),$$

with the $I$- and $x$-equations unchanged; $q = \nu = 0$ gives the system above. A [solution of the model](is-solution.md) satisfies these equations at every $t \ge 0$.

Let $\mathcal{R}_0 = \beta/(\gamma + \mu)$ and let $\Omega = \{(S, I, x) : S, I \ge 0,\ S + I \le 1,\ 0 \le x \le 1\}$ be the feasible region. An equilibrium is a state whose constant path is a solution. Distances are sup distances of triples. A state $E$ is *Lyapunov stable* for the solutions starting in a set $D$ if for every $\varepsilon > 0$ there is $\eta > 0$ such that every solution starting in $D$ within $\eta$ of $E$ stays within $\varepsilon$ of $E$ for all $t \ge 0$; it *attracts* them if for some $\eta > 0$ every such solution starting within $\eta$ of $E$ tends to $E$; it is *locally asymptotically stable* if both hold for all solutions, and *unstable* if it is not Lyapunov stable for the solutions starting in $\Omega$.

**Without vaccination** ($q = \nu = 0$):

1. At every state, $x(1-x)(\pi_A - \pi_N) = x(\pi_A - \bar\pi)$, where $\bar\pi$ is the mean payoff of the symmetric game with payoff matrix $\begin{pmatrix} -\beta I\xi & -p\beta I\xi \\ -p\beta I\xi - c & -p^2\beta I\xi - c \end{pmatrix}$ (rows: a non-adherer and an adherer; columns: their partner) at the strategy frequencies $(1-x, x)$; and, for each fixed $I$, a function $x$ solves $\dot x = x(1-x)(\pi_A - \pi_N)$ at every $t \ge 0$ if and only if $(1-x, x)$ solves the [replicator equation](../../../population-dynamics/replicator-dynamics/is-solution.md) of this game.
2. The equilibria with $I = 0$ are exactly $(1, 0, 0)$ and $(1, 0, 1)$. The first is locally asymptotically stable if $\mathcal{R}_0 < 1$ and unstable if $\mathcal{R}_0 > 1$; the second is unstable.
3. For $I \ne 0$, $(S, I, 0)$ is an equilibrium if and only if $S = 1/\mathcal{R}_0$ and $I = \frac{\mu + \delta}{\mu + \delta + \gamma}\big(1 - \frac{1}{\mathcal{R}_0}\big)$, and $(S, I, 1)$ is one if and only if $S = 1/(p\mathcal{R}_0)$ and $I = \frac{\mu + \delta}{\mu + \delta + \gamma}\big(1 - \frac{1}{p\mathcal{R}_0}\big)$; an equilibrium $(S, I, 0)$ in $\Omega$ with $I > 0$ exists if and only if $\mathcal{R}_0 > 1$, and one $(S, I, 1)$ if and only if $p\mathcal{R}_0 > 1$.
4. For $I \ne 0$ and $0 < x < 1$, $(S, I, x)$ is an equilibrium if and only if it is $(S^*_m, I^*_m, x^*_m)$, where

    $$I^*_m = \frac{\mu + \delta}{(1-p)(\gamma + \mu)(\mu + \delta)\,\xi/c + \gamma + \mu + \delta}, \qquad S^*_m = \frac{(1-p)(\gamma+\mu)\,\xi}{c}\, I^*_m, \qquad x^*_m = \frac{1}{1-p}\Big(1 - \frac{\gamma + \mu}{\beta S^*_m}\Big);$$

    there is an equilibrium in $\Omega$ with $I > 0$ and $0 < x < 1$ if and only if $0 < x^*_m < 1$. The formulas for $S^*_m$, $I^*_m$ and $x^*_m$ take equal values at any two real pairs $(c, \xi)$ with equal $c/\xi$ (with $a/0 = 0$). If $0 < x^*_m < 1$, then $(S^*_m, I^*_m, x^*_m)$ is locally asymptotically stable, $E_0 = \big(1/\mathcal{R}_0, \frac{\mu + \delta}{\mu + \delta + \gamma}(1 - 1/\mathcal{R}_0), 0\big)$ is unstable, and, if $p\mathcal{R}_0 > 1$, so is $E_1 = \big(1/(p\mathcal{R}_0), \frac{\mu + \delta}{\mu + \delta + \gamma}(1 - 1/(p\mathcal{R}_0)), 1\big)$.
5. If $\mathcal{R}_0 > 1$, then $E_0$ is Lyapunov stable for the solutions starting in $\Omega$ if and only if $c/\xi \ge (\mathcal{R}_0 - 1)(1-p)(\gamma+\mu)(\mu+\delta)/(\gamma+\mu+\delta)$; in that case it also attracts them; and this inequality holds if and only if $x^*_m \le 0$.

**With vaccination**, for $0 \le q \le 1$ and $\nu \ge 0$, let $S^0 = \frac{\mu(1-q) + \delta}{\mu + \nu + \delta}$. The equilibria with $I = 0$ are exactly $(S^0, 0, 0)$ and $(S^0, 0, 1)$; the first is locally asymptotically stable if $\mathcal{R}_0 S^0 < 1$ and unstable if $\mathcal{R}_0 S^0 > 1$, and the second is unstable. For $I \ne 0$, $(S, I, 0)$ is an equilibrium if and only if $S = 1/\mathcal{R}_0$ and $I = \big[\mu(1-q) + \delta - (\mu + \nu + \delta)/\mathcal{R}_0\big]/(\gamma + \mu + \delta)$; $(S, I, 1)$ is one if and only if the same holds with $p\mathcal{R}_0$ in place of $\mathcal{R}_0$; and, for $0 < x < 1$, $(S, I, x)$ is one if and only if

$$I = \frac{\mu(1-q) + \delta}{(1-p)(\gamma + \mu)(\mu + \nu + \delta)\,\xi/c + \gamma + \mu + \delta}, \qquad S = \frac{(1-p)(\gamma+\mu)\,\xi}{c}\, I, \qquad x = \frac{1}{1-p}\Big(1 - \frac{\gamma + \mu}{\beta S}\Big).$$

## Sources

- C. M. Saad-Roy, A. Traulsen, "Dynamics in a behavioral–epidemiological model for individual adherence to a nonpharmaceutical intervention", Proceedings of the National Academy of Sciences USA 120 (2023) e2311584120, with its SI Appendix, <https://doi.org/10.1073/pnas.2311584120>. Model Framework (eqs. 1, 2 and 3a–3c) gives the model, the payoff matrix and the replicator equation as the rule of social learning. SI Appendix Theorem 1 lists the equilibria $(1, 0, 0)$, $(1, 0, 1)$, $E_0$ (part 3a, for $\mathcal{R}_0 > 1$), $E_1$ (part 3b, for $p\mathcal{R}_0 > 1$) and $(S^*_m, I^*_m, x^*_m)$ (part 3c, eqs. 1–3 of the SI Appendix), and its proof notes that $E_0$ and $E_1$ lie in the feasible region only for $\mathcal{R}_0 > 1$, respectively $p\mathcal{R}_0 > 1$. SI Appendix Theorem 2 gives the local asymptotic stability of $(1, 0, 0)$ for $\mathcal{R}_0 < 1$, its instability for $\mathcal{R}_0 > 1$ and the instability of $(1, 0, 1)$ (parts 1–2), the local asymptotic stability of $E_0$ for $c/\xi$ above the threshold and its instability below it (part 3a), and the local asymptotic stability of $(S^*_m, I^*_m, x^*_m)$ (parts 3b–3c). Materials and Methods A (eqs. 4–6) adds that $S^*_m$, $I^*_m$ and $x^*_m$ depend on $c$ and $\xi$ only through $c/\xi$, that $(S^*_m, I^*_m, x^*_m)$ exists only when $0 < x^*_m < 1$ and is then locally stable while $E_0$ and $E_1$ (if it exists) are unstable, and that $E_1$ does not exist for $p\mathcal{R}_0 < 1$; the caption of Fig. 4 gives the value of $c/\xi$ at which $x^*_m = 0$. With vaccination, Materials and Methods B (eqs. 7–13) gives the model, $S^0$, the reproduction number $\mathcal{R}_0 S^0$ and the endemic equilibria, and SI Appendix Theorems 3 and 4 give the equilibria (eqs. 17–19 of the SI Appendix) and their stability. The source states no sign conditions on the rates and no state space; those above are made explicit here. Two parts go beyond the source: the stability and attraction of $E_0$ when $c/\xi$ equals the threshold (SI Appendix Theorem 2(3a) has strict inequalities only), and the existence of $(S^*_m, I^*_m, x^*_m)$ when $p\mathcal{R}_0 = 1$ (SI Appendix Theorem 1(3c) treats $p\mathcal{R}_0 > 1$ and $p\mathcal{R}_0 < 1$).
