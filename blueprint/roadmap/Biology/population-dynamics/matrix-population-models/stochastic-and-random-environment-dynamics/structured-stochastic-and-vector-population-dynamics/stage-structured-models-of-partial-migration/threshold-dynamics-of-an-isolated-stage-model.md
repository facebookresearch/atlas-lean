# Threshold dynamics of an isolated stage model

This page concerns the long-term behaviour of an isolated migrant or resident population whose stage-transition and survival probabilities decrease with the density of the stage. It asks how the reproduction number of the model's linearization at the origin decides between extinction and persistence of the population.

**Nonlinear model.** For an $n$-stage population, let $x_i(t)$ be the number of individuals in stage $i$ at time $t$, let $f_j$ ($2 \le j \le n$) be the fecundities, and let $t_i(x)$, $1 \le i \le n$, be density-dependent survival probabilities. Write $s_i(x) := x\,t_i(x)$, and use the stage map in which the last stage also survives in place and the first stage does not reproduce:

$$x_1(t+1) = \sum_{j=2}^{n} f_j x_j(t), \qquad x_{i+1}(t+1) = s_i(x_i(t)) \ \ (1 \le i \le n-2), \qquad x_n(t+1) = s_{n-1}(x_{n-1}(t)) + s_n(x_n(t)).$$

Assume, for $i = 1, \dots, n$ and $j = 2, \dots, n$: (A1) $t_i \in C^1(\mathbb{R}_+)$, $0 < t_i \le 1$, strictly decreasing; (A2) $s_i$ strictly increasing and bounded; (A3) $f_j \ge 0$, $f_n > 0$ (Beverton–Holt $t_i(x) = b_i/(1 + c_i x)$ with $0 < b_i \le 1$, $c_i > 0$ is an example).

**Linearization.** The linearization at the origin has the Leslie-type matrix $A_0$ with $f_2, \dots, f_n$ in the first row, $a_i := t_i(0)$ on the subdiagonal ($1 \le i \le n-1$) and $a_n$ in the last diagonal entry. Its reproduction number is $R_0 = \rho(F_0(I - T_0)^{-1})$, where $\rho$ is the spectral radius and $F_0$ and $T_0$ are obtained from $A_0$ by setting all $a_i = 0$, respectively all $f_j = 0$.

**Theorem.** If every $s_i$ is strongly sublinear on $\mathbb{R}_+$ ($\lambda s_i(x) < s_i(\lambda x)$ for $0 < \lambda < 1$, $x > 0$), then for the isolated model, with $R_0$ the reproduction number of the linearization at the origin: if $R_0 < 1$ the origin is the only fixed point and is globally asymptotically stable; if $R_0 > 1$ there is a unique positive fixed point, which is locally stable and attracts every nonzero orbit.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../../../epidemiology/reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Expansion

The result follows from the cone limit-set trichotomy for monotone maps: if a continuous monotone map $F$ on $\mathbb{R}^n_+$ has an iterate $F^r$ that is strongly sublinear, strongly positive on nonzero points and order compact, then either all orbits are unbounded, or all converge to $0$, or there is a unique positive fixed point attracting all nonzero orbits. Bounded $s_i$ rules out unboundedness and the sign of $R_0 - 1$ (stability of the origin) selects between the other two alternatives.

## Sources

- Anushaya Mohapatra, Haley A. Ohms, David A. Lytle, Patrick De Leenheer, "Population models with partial migration", Journal of Difference Equations and Applications 22 (2016), 316–329, <https://doi.org/10.1080/10236198.2015.1091451>. Published version of arXiv:1510.00840, cited next; locators there refer to the arXiv version.
- Anushaya Mohapatra, Haley A. Ohms, David A. Lytle, Patrick De Leenheer, "Population models with partial migration", arXiv (2015). Theorem 3.6 (Section 3.2). <https://doi.org/10.48550/arXiv.1510.00840>
