# Deterministic depletion in irreversible homodimerization

For irreversible homodimerization $2A \to B$ with rate constant $k > 0$ and initial concentration $c_0 > 0$, the unique global solution of $\dot{c}_A = -2 k c_A^2$ on $[0, \infty)$ is $c_A(t) = c_0 / (1 + 2 k c_0 t)$, which equals $1 / (1 + 2 k t)$ at $c_0 = 1$ and decays to $0$ as $t \to \infty$.

**Setting.** Consider the deterministic mass-action ODE of irreversible homodimerization for concentration $c_A(t) = [A]$ at time $t \ge 0$,

$$\frac{dc_A}{dt} = -2 k c_A^2, \qquad c_A(0) = c_0,$$

with $k > 0$ and $c_0 \ge 0$.

**Theorem (Deterministic depletion).**

1. **Explicit global solution:** For every $k > 0$ and $c_0 \ge 0$, the unique continuously differentiable solution on $[0, \infty)$ is

$$c_A(t) = \frac{c_0}{1 + 2 k c_0 t} \qquad (t \ge 0),$$

which remains nonnegative (and strictly positive when $c_0 > 0$) for all $t \ge 0$ because the denominator $1 + 2 k c_0 t \ge 1$ never vanishes.

2. **Complete asymptotic depletion:** For every $c_0 \ge 0$, $\lim_{t \to \infty} c_A(t) = 0$.
3. **Unit-concentration specialization ($V = 1$, $n_0 = 1$, $c_0 = 1$):** At $c_0 = 1$,

$$c_A(t) = \frac{1}{1 + 2 k t} \longrightarrow 0 \qquad (t \to \infty),$$

so deterministic mass-action kinetics predicts complete exhaustion of species $A$ even from unit initial concentration.

## Depends on

- [Irreversible homodimerization reaction network](irreversible-homodimerization-network.md)

## Proof depends on

- [Irreversible homodimerization reaction network](irreversible-homodimerization-network.md)

## Sources

- D. J. Higham, "Modeling and Simulating Chemical Reactions", *SIAM Review* 50(2) (2008), 347–368, Sec. 7, Eqs. (15)–(16). <https://doi.org/10.1137/060666457>
- D. F. Anderson and T. G. Kurtz, *Stochastic Analysis of Biochemical Systems*, Springer (2015), Ch. 1, §1.1. <https://doi.org/10.1007/978-3-319-16895-1>
