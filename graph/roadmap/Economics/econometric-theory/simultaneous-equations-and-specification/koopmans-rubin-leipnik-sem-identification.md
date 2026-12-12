# Koopmans–Rubin–Leipnik Rank and Order Conditions for SEM Identification

**Theorem (Koopmans, Rubin and Leipnik).** Consider the linear simultaneous equations model $B y_t + \Gamma x_t = u_t$ with $B$ nonsingular, $\mathbb{E}[u_t \mid x_t] = 0$, $\mathbb{E}[u_t u_t^\top \mid x_t] = \Sigma$ positive definite, and $\mathbb{E}[x_t x_t^\top]$ nonsingular. Let $A = [\,B \;\; \Gamma\,]$ and suppose the first structural equation satisfies the linear homogeneous restrictions $a_1 \Phi = 0$, where $\Phi$ is a known $(G+K) \times R$ matrix of rank $R$, together with a scale normalization of $a_1$. Assume no restrictions are placed on $\Sigma$ or on the other equations.

1. **Rank condition.** The first equation is identified if and only if

    $$
    \operatorname{rank}(A \Phi) = G - 1 .
    $$

2. **Order condition.** A necessary condition for identification is $R \ge G - 1$. For pure exclusion restrictions, in which the first equation contains $G_1$ endogenous and $K_1$ exogenous variables, this reads

    $$
    K - K_1 \ge G_1 - 1,
    $$

    that is, the number of excluded exogenous variables is at least the number of included right-hand endogenous variables.

3. **Reduced-form version.** Under exclusion restrictions, partition the reduced-form coefficient matrix as $\Pi = \begin{bmatrix} \Pi_{11} & \Pi_{12} \\ \Pi_{21} & \Pi_{22} \end{bmatrix}$, where the rows correspond to the $G_1$ included and $G - G_1$ excluded endogenous variables and the columns to the $K_1$ included and $K - K_1$ excluded exogenous variables. The rank condition is equivalent to $\operatorname{rank}(\Pi_{12}) = G_1 - 1$.

The equation is called exactly identified when the rank condition holds with $R = G - 1$ and overidentified when it holds with $R \gt G - 1$.

## Depends on

- [Linear Simultaneous Equations Model](linear-simultaneous-equations-model.md)

## Proof depends on

- [Linear Simultaneous Equations Model](linear-simultaneous-equations-model.md)

## Expansion

- **Observational equivalence.** Show that two structures generate the same distribution of $(y_t, x_t)$ given $x_t$ (equivalently the same $(\Pi, \Omega)$ under the stated moment assumptions) if and only if they differ by left multiplication by a nonsingular matrix $F$, using $\Pi = -B^{-1}\Gamma$ and $\Omega = B^{-1}\Sigma B^{-\top}$, and that $\Pi$ is recovered from second moments because $\mathbb{E}[x_t x_t^\top]$ is nonsingular.
- **Admissible first rows.** The first row of an observationally equivalent structure has the form $f A$ for a nonzero row vector $f$; it satisfies the restrictions exactly when $f$ lies in the left null space $\{f : f A \Phi = 0\}$. This space contains $e_1^\top$ because $e_1^\top A = a_1$, and it has dimension $G - \operatorname{rank}(A \Phi)$.
- **Rank condition.** Since $A$ has full row rank $G$, the map $f \mapsto f A$ is injective, so the admissible first rows are scalar multiples of $a_1$ exactly when the left null space is one-dimensional, that is, when $\operatorname{rank}(A\Phi) = G - 1$; the normalization then pins down the scalar. Any admissible $f$ can be completed to a nonsingular $F$ with first row $f$, which shows necessity.
- **Order condition.** The matrix $A\Phi$ has $R$ columns, so its rank is at most $R$, giving $R \ge G - 1$ as a necessary condition; for exclusions $R = (G - G_1) + (K - K_1)$, which yields $K - K_1 \ge G_1 - 1$.
- **Reduced-form form.** Using $\Gamma = -B\Pi$, rewrite the exclusion restrictions on $a_1$ as linear equations $\beta_1^\top \Pi_{12} = 0$ in the included endogenous coefficients $\beta_1 \in \mathbb{R}^{G_1}$, and show that this system has a one-dimensional solution space exactly when $\operatorname{rank}(\Pi_{12}) = G_1 - 1$; relate this to $\operatorname{rank}(A\Phi)$ through the block structure of $A \Phi$ after multiplying by $B^{-1}$.

## Sources

- Tjalling C. Koopmans, "Identification Problems in Economic Model Construction", *Econometrica* 17(2):125–144, 1949, [doi:10.2307/1905689](https://doi.org/10.2307/1905689).
- Tjalling C. Koopmans, Herman Rubin and Roy B. Leipnik, "Measuring the Equation Systems of Dynamic Economics", in T. C. Koopmans (ed.), *Statistical Inference in Dynamic Economic Models*, Cowles Commission Monograph 10, Wiley, 1950, pp. 53–237.
