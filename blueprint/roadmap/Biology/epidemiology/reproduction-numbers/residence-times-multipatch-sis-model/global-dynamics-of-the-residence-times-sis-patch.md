# Global dynamics of the residence-times SIS patch model

This page is about the long-run behaviour of an $n$-patch SIS model in which the residents of each patch spend fixed fractions of their time in every patch. It asks, in terms of the basic reproduction number, when the disease dies out everywhere and when it settles at one endemic state.

**Model.** Residents of patch $i \in \{1, \dots, n\}$ have births $b_i$, deaths $d_i$ and recovery $\gamma_i$, with no disease deaths, so $N_i = S_i + I_i \to b_i/d_i$. Here $S_i$ and $I_i$ are the susceptible and the infected residents of patch $i$, and $N_i$ is their total. They spend the fraction $p_{ij} \in [0,1]$ of their time in patch $j$. The **residence-times matrix** $\mathbb{P} = (p_{ij})$ satisfies (HP1) every column has a positive entry and (HP2) every row sums to $1$. Patch $j$ carries an environmental risk $\beta_j$ per unit time. The effective population present in patch $j$ is $\sum_kp_{kj}N_k$, of which $\sum_kp_{kj}I_k$ is infected, so the incidence on patch-$i$ susceptibles is $\sum_j\beta_j\,p_{ij}S_i\,\frac{\sum_kp_{kj}I_k}{\sum_kp_{kj}N_k}$. On the limiting population sizes, with $\bar N = (b_i/d_i)_i$, $\tilde N = \mathbb{P}^{t}\bar N$ and $\mathcal{B} = (\beta_j)_j$, the infected vector $I = (I_i)_i$ obeys

$$
\dot I = \mathrm{diag}(\bar N - I)\,\mathbb{P}\,\mathrm{diag}(\mathcal{B})\,\mathrm{diag}(\tilde N)^{-1}\mathbb{P}^{t}I - \mathrm{diag}(d + \gamma)I
$$

on the invariant box $0 \le I \le \bar N$. The basic reproduction number is

$$
\mathcal{R}_0 = \rho\left(\mathrm{diag}(\bar N)\,\mathbb{P}\,\mathrm{diag}(\mathcal{B})\,\mathrm{diag}(\tilde N)^{-1}\mathbb{P}^{t}\,\mathrm{diag}(d+\gamma)^{-1}\right).
$$

**Notation.** $\mathbb{P}^{t}$ is the transpose of $\mathbb{P}$, and $\mathrm{diag}(v)$ is the diagonal matrix whose diagonal entries are the components of the vector $v$. The vectors $d = (d_i)_i$ and $\gamma = (\gamma_i)_i$ collect the death and recovery rates. $\rho(A)$ is the spectral radius of a square matrix $A$, the largest modulus of its eigenvalues. Vector inequalities are componentwise, and $v \gg 0$ means that every component of $v$ is positive. A square matrix $A = (a_{ik})$ is irreducible when the directed graph on $\{1, \dots, n\}$ with an edge from $i$ to $k \neq i$ whenever $a_{ik} \neq 0$ is strongly connected. The disease-free equilibrium is $I = 0$, and an endemic equilibrium is an equilibrium $\bar I \gg 0$. An equilibrium is globally asymptotically stable when it is stable and attracts every solution in the box that does not start at another equilibrium.

**Theorem.** Suppose that the residence-times matrix $\mathbb{P}$ is irreducible and that $\mathbb{P}\,\mathrm{diag}(\mathcal{B})\,\mathrm{diag}(\tilde N)^{-1}\mathbb{P}^{t}$, equivalently $\mathbb{P}\,\mathrm{diag}(\mathcal{B})\,\mathbb{P}^{t}$, is irreducible. Then:
1. If $\mathcal{R}_0 \le 1$, the disease-free equilibrium $I = 0$ is globally asymptotically stable. If $\mathcal{R}_0 > 1$ it is unstable.
2. If $\mathcal{R}_0 > 1$, there is a unique endemic equilibrium $\bar I \gg 0$, and it is globally asymptotically stable.

## Depends on

- [Basic reproduction number of the next-generation matrix](../next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../next-generation-matrix-and-the-basic-reproductio/r0.md)

## Expansion

This theorem is the source's Theorem 2.1 restricted to those irreducible residence-times matrices $\mathbb P$ for which $\mathbb{P}\,\mathrm{diag}(\mathcal{B})\,\mathbb{P}^{t}$ is also irreducible. The source states the theorem under the hypothesis that $\mathbb P$ is irreducible, and nothing more. The two irreducibility conditions are independent: a triangular two-patch $\mathbb P$ is reducible while $\mathbb{P}\,\mathrm{diag}(\mathcal{B})\,\mathbb{P}^{t}$ can be irreducible, and the swap example below is irreducible while $\mathbb{P}\,\mathrm{diag}(\mathcal{B})\,\mathbb{P}^{t}$ is diagonal. So this page keeps the source's hypothesis and adds the second condition.

The two matrices in the second condition have the same zero pattern, because $\tilde N \gg 0$ by (HP1). The second condition is needed. The source's proof step "since $\mathbb P$ is irreducible, the Jacobian of the $I$-system is irreducible" fails, because the off-diagonal pattern of the Jacobian is that of $\mathbb{P}\,\mathrm{diag}(\mathcal{B})\,\mathrm{diag}(\tilde N)^{-1}\mathbb{P}^{t}$, which can be reducible when $\mathbb P$ is irreducible. For $n = 2$ and $\mathbb P = \begin{pmatrix}0 & 1\\ 1 & 0\end{pmatrix}$, which is irreducible and satisfies (HP1)-(HP2), one has $\tilde N = (\bar N_2, \bar N_1)$, the matrix $\mathbb{P}\,\mathrm{diag}(\mathcal{B})\,\mathrm{diag}(\tilde N)^{-1}\mathbb{P}^{t} = \mathrm{diag}(\beta_2/\bar N_1, \beta_1/\bar N_2)$ is diagonal, and the system decouples into $\dot I_1 = \beta_2(1 - I_1/\bar N_1)I_1 - (d_1+\gamma_1)I_1$ and $\dot I_2 = \beta_1(1 - I_2/\bar N_2)I_2 - (d_2+\gamma_2)I_2$, with $\mathcal R_0 = \max\{\beta_2/(d_1+\gamma_1), \beta_1/(d_2+\gamma_2)\}$. If $\beta_2 > d_1 + \gamma_1$ and $\beta_1 < d_2 + \gamma_2$, then $\mathcal R_0 > 1$ but $I_2(t) \to 0$ for every initial condition, so no endemic equilibrium $\bar I \gg 0$ exists and statement 2 fails under the source's hypothesis alone. The hypotheses on this page hold, for example, when $\mathcal B \gg 0$ and $\mathbb P$ is irreducible with positive diagonal, since then $[\mathbb{P}\,\mathrm{diag}(\mathcal{B})\,\mathbb{P}^{t}]_{ik} \ge p_{ik}\beta_kp_{kk}$.

Each total population converges to $b_i/d_i$, so the theory of asymptotically autonomous triangular systems reduces the model to the $I$-system on the box. That system is cooperative: off-diagonal Jacobian entries $(\bar N_i - I_i)[\mathbb{P}\mathrm{diag}(\mathcal{B})\mathrm{diag}(\tilde N)^{-1}\mathbb{P}^{t}]_{ik} \ge 0$. For $I \ll \bar N$ its Jacobian has the off-diagonal zero pattern of $\mathbb{P}\mathrm{diag}(\mathcal{B})\mathrm{diag}(\tilde N)^{-1}\mathbb{P}^{t}$, so it is irreducible under the hypothesis of the theorem (irreducibility of $\mathbb{P}$ alone does not suffice, as the swap example shows), and the Jacobian decreases as $I$ increases, i.e. the system is strictly sublinear. Hirsch's theorem for such systems gives the dichotomy: either all orbits tend to $0$, or there is a unique interior equilibrium attracting all nonzero orbits. Which case occurs is decided by the sign of the stability modulus of the Jacobian at $0$, i.e. by $\mathcal{R}_0$ versus $1$ (van den Driessche–Watmough).

## Sources

- Derdei Bichara, Yun Kang, Carlos Castillo-Chavez, Richard Horan and Charles Perrings, "SIS and SIR epidemic models under virtual dispersal", arXiv:1503.08881 (2015), Theorem 2.1 (Section 2), <https://doi.org/10.48550/arXiv.1503.08881>. Published version: Bulletin of Mathematical Biology 77(11) (2015), 2004–2034, <https://doi.org/10.1007/s11538-015-0113-5>; the locator above refers to the arXiv version.
