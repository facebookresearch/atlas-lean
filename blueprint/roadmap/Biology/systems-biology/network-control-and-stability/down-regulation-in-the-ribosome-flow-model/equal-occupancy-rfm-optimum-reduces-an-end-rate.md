# Equal-occupancy RFM optimum reduces an end rate

This page concerns the budgeted down-regulation problem for a ribosome flow model whose rates give the same steady-state density at every site. It asks which single rate should take the whole reduction budget so that the steady-state production rate becomes as small as possible.

**Model.** The ribosome flow model (RFM) with $n$ sites has normalised ribosome densities $x_i(t) \in [0,1]$ and positive transition rates $\lambda_0$ (initiation), $\lambda_1, \dots, \lambda_{n-1}$ (elongation) and $\lambda_n$ (exit):

$$\dot x_i = \lambda_{i-1} x_{i-1}(1 - x_i) - \lambda_i x_i (1 - x_{i+1}), \qquad i = 1,\dots,n,$$

with the conventions $x_0 \equiv 1$, $x_{n+1} \equiv 0$. There is a unique globally asymptotically stable steady state $e(\lambda) = (e_1(\lambda), \dots, e_n(\lambda)) \in (0,1)^n$, and the production rate $R(t) = \lambda_n x_n(t)$ converges to $R(\lambda) = \lambda_n e_n(\lambda)$. The sensitivities are $s_i = \partial R / \partial \lambda_i$. The steady-state densities are equal to a common value $e_c$ when $e_1(\lambda) = \dots = e_n(\lambda) = e_c$.

**Problem (budgeted down-regulation).** Given rates $\lambda = (\lambda_0, \dots, \lambda_n)$ and a total reduction budget $b > 0$ small enough that all reduced rates stay positive, minimise $R(\eta)$ over the simplex $\Omega = \{\lambda - v : v \in \mathbb R^{n+1}_{\ge 0},\ \sum_i v_i = b\}$. Its vertices are the $n+1$ vectors obtained from $\lambda$ by subtracting $b$ from one coordinate. An optimum is a minimiser of $R$ over $\Omega$. It reduces the initiation rate when it is $(\lambda_0 - b, \lambda_1, \dots, \lambda_n)$, and the exit rate when it is $(\lambda_0, \dots, \lambda_{n-1}, \lambda_n - b)$.

**Theorem.** If the rates make all steady-state densities equal to a common value $e_c$, the unique optimum reduces the initiation rate $\lambda_0$ when $e_c < 1/2$ and the exit rate $\lambda_n$ when $e_c > 1/2$; for $e_c = 1/2$ both are optimal.

## Expansion

The source derives this result from the sensitivity profile via its Proposition 2: for equal occupancies the sensitivity $s_i$ is maximised at the left end when the lattice is sparse and at the right end when it is crowded. This matches the particle–hole symmetry of the RFM (replacing $x_i$ by $1 - x_{n+1-i}$ reverses the order of the rates). The same structure was observed in stochastic exclusion simulations.

## Sources

- Y. Zarai, M. Margaliot, T. Tuller, "Optimal down regulation of mRNA translation", *Scientific Reports* (2017), section "Main Results", Proposition 4, <https://doi.org/10.1038/srep41243> (PMC5264618).
