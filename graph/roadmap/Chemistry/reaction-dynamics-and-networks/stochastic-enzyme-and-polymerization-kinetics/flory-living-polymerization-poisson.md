# Flory Poisson Distribution for Living Polymerization

In living chain-growth polymerization with instantaneous initiation, no termination or transfer, and length-independent propagation, the number of monomers added to each chain is Poisson distributed, so the dispersity $1 + \nu/(1+\nu)^2$ tends to 1 as the kinetic chain length $\nu$ grows.

Model. At time $0$ exactly $I_0 \ge 1$ chains are initiated, each consisting of one unit, and no further initiation, termination, chain transfer or depropagation occurs. Monomer concentration $[M](t) > 0$ is a continuous function of time, and every chain, whatever its length, adds monomer units with the same propagation rate constant $k_p > 0$. Thus, writing $N_x(t)$ for the number of chains with $x \ge 1$ units, the mean-field rate equations are

$$
\frac{dN_1}{dt} = -k_p [M] N_1, \qquad \frac{dN_x}{dt} = k_p [M] \bigl(N_{x-1} - N_x\bigr) \quad (x \ge 2),
$$

with $N_1(0) = I_0$ and $N_x(0) = 0$ for $x \ge 2$; equivalently, each chain grows by an inhomogeneous Poisson process of intensity $k_p[M](t)$, independently of the other chains. Define the kinetic chain length $\nu(t) = \int_0^t k_p [M](s)\, ds$, the mean number of monomers added per chain.

Theorem. For every $t \ge 0$ and $x \ge 0$,

$$
\frac{N_{x+1}(t)}{I_0} = e^{-\nu(t)} \frac{\nu(t)^x}{x!},
$$

so the number of added units per chain is Poisson with mean $\nu = \nu(t)$. Consequently

$$
X_n = 1 + \nu, \qquad X_w = \frac{1 + 3\nu + \nu^2}{1 + \nu}, \qquad \frac{X_w}{X_n} = 1 + \frac{\nu}{(1+\nu)^2},
$$

and the dispersity, which never exceeds $5/4$ (attained at $\nu = 1$), tends to $1$ as $\nu \to \infty$.

## Context

Flory's Poisson law explains the exceptionally narrow molecular-weight distributions of living anionic, cationic and controlled radical polymerizations and is the ideal against which slow initiation and termination effects are measured.

## Depends on

None.

## Proof depends on

None.

## Expansion

Changing the time variable to $\nu$, which is strictly increasing because $k_p[M] > 0$, turns the rate equations into the constant-coefficient chain $dN_x/d\nu = N_{x-1} - N_x$, whose unique solution from the given data is $I_0 e^{-\nu}\nu^{x-1}/(x-1)!$, verified by induction on $x$ or by generating functions. The averages follow from the Poisson moments $\mathbb{E}K = \nu$ and $\mathbb{E}K^2 = \nu + \nu^2$ applied to the length $1 + K$, since $X_w = \mathbb{E}(1+K)^2 / \mathbb{E}(1+K)$. The bound $\nu/(1+\nu)^2 \le 1/4$ follows from the arithmetic–geometric mean inequality. Prerequisites are the solution theory of linear ODE systems on sequence spaces (or of inhomogeneous Poisson processes via a time change) and the Poisson moment formulas.

## Sources

- P. J. Flory, Molecular size distribution in ethylene oxide polymers, J. Am. Chem. Soc. 62 (1940) 1561–1565. [doi:10.1021/ja01863a066](https://doi.org/10.1021/ja01863a066)
