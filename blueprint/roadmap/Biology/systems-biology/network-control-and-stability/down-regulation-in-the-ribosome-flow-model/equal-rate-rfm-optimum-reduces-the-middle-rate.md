# Equal-rate RFM optimum reduces the middle rate

This page concerns the budgeted down-regulation problem for a ribosome flow model whose transition rates are all equal. It asks which single rate should take the whole reduction budget so that the steady-state production rate becomes as small as possible.

**Model.** The ribosome flow model (RFM) with $n$ sites has normalised ribosome densities $x_i(t) \in [0,1]$ and positive transition rates $\lambda_0$ (initiation), $\lambda_1, \dots, \lambda_{n-1}$ (elongation) and $\lambda_n$ (exit):

$$\dot x_i = \lambda_{i-1} x_{i-1}(1 - x_i) - \lambda_i x_i (1 - x_{i+1}), \qquad i = 1,\dots,n,$$

with the conventions $x_0 \equiv 1$, $x_{n+1} \equiv 0$. Thus $\lambda_k$ is the transition rate from site $k$ to site $k+1$, where site $0$ stands for the entry and site $n+1$ for the exit. There is a unique globally asymptotically stable steady state $e(\lambda) \in (0,1)^n$, and the production rate $R(t) = \lambda_n x_n(t)$ converges to $R(\lambda) = \lambda_n e_n(\lambda)$. The sensitivities are $s_i = \partial R / \partial \lambda_i$.

**Problem (budgeted down-regulation).** Given rates $\lambda = (\lambda_0, \dots, \lambda_n)$ and a total reduction budget $b > 0$ small enough that all reduced rates stay positive, minimise $R(\eta)$ over the simplex $\Omega = \{\lambda - v : v \in \mathbb R^{n+1}_{\ge 0},\ \sum_i v_i = b\}$, whose vertices are $\lambda - b\, e_i$, $i = 0, \dots, n$. Here $e_i$ is the vector with entry $1$ in coordinate $i$ and $0$ elsewhere. An optimum is a minimiser of $R$ over $\Omega$, and an optimum reduces $\lambda_k$ when it is $\lambda - b\, e_k$. All rates are equal when $\lambda_0 = \lambda_1 = \dots = \lambda_n$. For even $n$, the middle rate $\lambda_{n/2}$ is the rate from site $n/2$ to site $n/2 + 1$. For odd $n$, $\lambda_{(n-1)/2}$ is the rate from site $(n-1)/2$ to site $(n+1)/2$, and $\lambda_{(n+1)/2}$ is the rate from site $(n+1)/2$ to site $(n+3)/2$.

**Theorem.** If all rates are equal, the unique optimum for even $n$ reduces the middle rate $\lambda_{n/2}$; for odd $n$ the two optima reduce $\lambda_{(n-1)/2}$ or $\lambda_{(n+1)/2}$ (edge effect: the output is least sensitive to rates near the ends).

## Expansion

The source derives this result from the sensitivity profile via its Proposition 2: for equal rates the sensitivity $s_i$ peaks at the centre of the chain. The same structure was observed in stochastic exclusion simulations.

## Sources

- Y. Zarai, M. Margaliot, T. Tuller, "Optimal down regulation of mRNA translation", *Scientific Reports* (2017), section "Main Results", Proposition 3, <https://doi.org/10.1038/srep41243> (PMC5264618).
