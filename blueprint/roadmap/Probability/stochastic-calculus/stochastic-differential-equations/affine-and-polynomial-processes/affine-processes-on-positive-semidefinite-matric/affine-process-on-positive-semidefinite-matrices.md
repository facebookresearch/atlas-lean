# Affine process on positive semidefinite matrices

Let $S_d$ be the space of real symmetric $d \times d$ matrices with the scalar product $\langle x, y\rangle = \mathrm{Tr}(xy)$, and $S_d^+$ the cone
of positive semidefinite matrices. Let $X$ be a time-homogeneous Markov process with state space $S_d^+$: transition kernels $p_t$ on $S_d^+$ with $p_t(x, S_d^+) \le 1$,
$p_0(x, \cdot) = \delta_x$ and the Chapman–Kolmogorov equations, semigroup $P_tf(x) = \int_{S_d^+}f(\xi)\,p_t(x, d\xi)$ for bounded Borel $f$, and laws $P^x$
under which $E^x[f(X_{t+s}) \mid \mathcal F_t] = P_sf(X_t)$; the process may be not conservative; extend it to $S_d^+ \cup \{\Delta\}$ by
$p_t(x, \{\Delta\}) = 1 - p_t(x, S_d^+)$, $p_t(\Delta, \{\Delta\}) = 1$ and $f(\Delta) = 0$.

$X$ is *affine* if

1. it is stochastically continuous: $\int f\,dp_s(x, \cdot) \to \int f\,dp_t(x, \cdot)$ as $s \to t$ for every bounded continuous $f : S_d^+ \to \mathbb{R}$, every $t \ge 0$ and every
   $x \in S_d^+$; and
2. its Laplace transform depends exponential-affinely on the initial state: there are functions $\phi : \mathbb{R}_+ \times S_d^+ \to \mathbb{R}_+$ and
   $\psi : \mathbb{R}_+ \times S_d^+ \to S_d^+$ with

    $$P_te^{-\langle u, \cdot\rangle}(x) = \int_{S_d^+}e^{-\langle u, \xi\rangle}p_t(x, d\xi) = e^{-\phi(t, u) - \langle\psi(t, u), x\rangle}\qquad\text{for all } t \ge 0 \text{ and } u, x \in S_d^+ .$$

An affine process is *regular* if the derivatives $F(u) = \partial_t\phi(t, u)|_{t=0+}$ and $R(u) = \partial_t\psi(t, u)|_{t=0+}$ exist and are
continuous at $u = 0$.

## Depends on

- [Conditional expectation given a σ-field](../../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

None. This page is a definition; it asserts nothing that needs a proof.

## Sources

- C. Cuchiero, D. Filipović, E. Mayerhofer and J. Teichmann, "Affine processes on positive semidefinite matrices", *The Annals of Applied Probability* 21(2):397–463, 2011, <https://doi.org/10.1214/10-aap710>, Section 1 (notation: $S_d$, $S_d^+$, $\langle x, y\rangle = \mathrm{Tr}(xy)$), the set-up of Section 2 (non-conservative semigroup and its extension to $S_d^+ \cup \{\Delta\}$), Definitions 2.1 and 2.2.
