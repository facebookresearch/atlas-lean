# Variational min-max formula and monotonicity of Godunov's numerical flux

For any continuously differentiable flux $f$, Godunov's numerical flux admits an explicit closed-form variational min-max formula on the interval between $u_L$ and $u_R$, and is nondecreasing in $u_L$ and nonincreasing in $u_R$.

Let $f \in C^1(\mathbb{R})$. For every $u_L, u_R \in \mathbb{R}$, Godunov's numerical flux equals

$$
F^G(u_L, u_R) = \begin{cases} \min_{u \in [u_L, u_R]} f(u), & u_L \le u_R, \\[4pt] \max_{u \in [u_R, u_L]} f(u), & u_L > u_R. \end{cases}
$$

Consequently:

1. (**Consistency and Lipschitz continuity**) $F^G(u, u) = f(u)$ and $F^G$ is locally Lipschitz with the same local Lipschitz constant as $f$;
2. (**Flux monotonicity**) $F^G(u_L, u_R)$ is nondecreasing in $u_L$ and nonincreasing in $u_R$;
3. (**Scheme monotonicity under CFL**) for $U_j^n \in [a, b]$, under the CFL condition $\lambda \sup_{u \in [a, b]} |f'(u)| \le 1$, the Godunov update $H(u_{j-1}, u_j, u_{j+1}) = u_j - \lambda (F^G(u_j, u_{j+1}) - F^G(u_{j-1}, u_j))$ is a nondecreasing function of each argument $u_{j-1}, u_j, u_{j+1}$.

## Depends on

- [Godunov's finite-volume method and numerical flux](godunov-numerical-flux.md)

## Proof depends on

- [Godunov's finite-volume method and numerical flux](godunov-numerical-flux.md)

## Sources

- [S. Osher, Riemann solvers, the entropy condition, and difference approximations, *SIAM J. Numer. Anal.* 21 (1984), 217–235](https://doi.org/10.1137/0721016), Lemma 2.1, pp. 220–221.
- [R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge Univ. Press, 2002](https://doi.org/10.1017/CBO9780511791253), Section 16.1, equation (16.10), pp. 356–357.
