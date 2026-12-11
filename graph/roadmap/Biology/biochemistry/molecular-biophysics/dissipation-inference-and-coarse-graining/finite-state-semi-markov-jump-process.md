# Finite-state semi-Markov jump process and trajectory relative entropy

A finite-state semi-Markov jump process is specified by non-negative transition-time densities $\psi_{\beta\alpha}(t)$ governing both the next state and the waiting time, inducing an embedded jump chain, stationary visit and state occupancies, and a trajectory-level relative entropy rate against time reversal.

**Transition-time densities and embedded jump chain.** Fix an integer $N \ge 2$ and finite state space $\{1, \dots, N\}$. For each pair $\alpha, \beta \in \{1, \dots, N\}$, let $\psi_{\beta\alpha} : (0, \infty) \to [0, \infty)$ be a measurable transition-time density with $\psi_{\alpha\alpha} \equiv 0$, representing the joint probability density that a system arriving at state $\alpha$ at time $0$ next jumps to $\beta$ at waiting time $t > 0$. Define the transition probabilities and residence-time density

$$
p_{\beta\alpha} = \int_0^\infty \psi_{\beta\alpha}(t)\,dt, \qquad \psi_\alpha(t) = \sum_{\beta=1}^N \psi_{\beta\alpha}(t),
$$

assuming $\sum_{\beta=1}^N p_{\beta\alpha} = 1$ for every $\alpha$ (the process leaves every state with probability $1$) and finite positive mean residence times

$$
\tau_\alpha = \int_0^\infty t\,\psi_\alpha(t)\,dt \in (0, \infty).
$$

Whenever $p_{\beta\alpha} > 0$, define the **conditional waiting-time density**

$$
\psi(t \mid \alpha \to \beta) = \frac{\psi_{\beta\alpha}(t)}{p_{\beta\alpha}},
$$

which integrates to $1$ on $(0, \infty)$. Assume the embedded discrete-time Markov chain with column-stochastic matrix $(p_{\beta\alpha})$ is irreducible; let $R = (R_1, \dots, R_N)$ be its unique normalized **stationary visit distribution** ($R_\beta = \sum_\alpha p_{\beta\alpha} R_\alpha$, $R_\alpha > 0$, $\sum_\alpha R_\alpha = 1$). Define the **mean step duration**, **stationary occupancy**, and **per-step stationary current** by

$$
T = \sum_{\alpha=1}^N \tau_\alpha R_\alpha > 0, \qquad \pi_\alpha = \frac{\tau_\alpha R_\alpha}{T}, \qquad J_{\beta\alpha}^{\mathrm{ss}} = p_{\beta\alpha} R_\alpha - p_{\alpha\beta} R_\beta.
$$

**Time reversal and trajectory relative entropy.** Fix a time-reversal involution $\alpha \mapsto \tilde\alpha$ on $\{1, \dots, N\}$ ($\tilde{\tilde\alpha} = \alpha$; for even states, $\tilde\alpha = \alpha$) satisfying the microreversibility support condition $p_{\beta\alpha} > 0 \iff p_{\tilde\alpha\tilde\beta} > 0$. A forward $n$-jump trajectory $\gamma$ starting after an initial jump $\alpha_0 \to \alpha_1$ at time $0$ is the sequence

$$
\gamma = \big\{(\alpha_1 \to \alpha_2, t_1),\, (\alpha_2 \to \alpha_3, t_2),\, \dots,\, (\alpha_n \to \alpha_{n+1}, t_n)\big\},
$$

with state sequence $\sigma = (\alpha_1, \dots, \alpha_{n+1})$ and conditional probability density

$$
P(\gamma) = \prod_{k=1}^n \psi_{\alpha_{k+1}, \alpha_k}(t_k), \qquad P(\sigma) = \prod_{k=1}^n p_{\alpha_{k+1}, \alpha_k}.
$$

Its **time-reversed trajectory** $\tilde\gamma$ conditioned on the initial jump $\tilde\alpha_{n+1} \to \tilde\alpha_n$ is

$$
\tilde\gamma = \big\{(\tilde\alpha_n \to \tilde\alpha_{n-1}, t_n),\, \dots,\, (\tilde\alpha_1 \to \tilde\alpha_0, t_1)\big\},
$$

with state sequence $\tilde\sigma = (\tilde\alpha_n, \dots, \tilde\alpha_0)$ and conditional density

$$
P(\tilde\gamma) = \prod_{k=1}^n \psi_{\tilde\alpha_{k-1}, \tilde\alpha_k}(t_k), \qquad P(\tilde\sigma) = \prod_{k=1}^n p_{\tilde\alpha_{k-1}, \tilde\alpha_k}.
$$

For two probability densities $f, g$ on $(0, \infty)$, let $D[f \,\|\, g] = \int_0^\infty f(t)\ln(f(t)/g(t))\,dt$ denote their Kullback–Leibler divergence (taken as $+\infty$ if the measure $f(t)\,dt$ is not absolutely continuous with respect to $g(t)\,dt$). When the limit exists, the **per-jump relative entropy** and **relative entropy rate per unit time** are defined by

$$
\delta S_{\mathrm{KLD}} = \lim_{n \to \infty} \frac{1}{n}\,\mathbb{E}_{P(\gamma)}\!\left[\ln\frac{P(\gamma)}{P(\tilde\gamma)}\right], \qquad \dot S_{\mathrm{KLD}} = \frac{\delta S_{\mathrm{KLD}}}{T},
$$

where the expectation averages over stationary initial jumps $(\alpha_0, \alpha_1)$ with weight $p_{\alpha_1, \alpha_0} R_{\alpha_0}$ and over the subsequent allowed transitions and waiting times against $P(\gamma)$.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Single-jump log-likelihood splitting for semi-Markov densities](single-jump-log-likelihood-splitting-lemma.md) splits one waiting-time integral into a jump-probability log-ratio and a waiting-time divergence.
- [Waiting-time contribution to the irreversibility of semi-Markov processes](waiting-time-contribution-to-the-irreversibility-of-semi-markov-processes.md) proves $\dot S_{\mathrm{KLD}}=\dot S_{\mathrm{aff}}+\dot S_{\mathrm{WTD}}$.
- [Irreversibility decomposition of second-order semi-Markov processes](second-order-semi-markov-irreversibility-decomposition.md) lifts the framework to directed state pairs $[ij]$.

## Sources

- I. A. Martínez, G. Bisker, J. M. Horowitz and J. M. R. Parrondo, "Inferring broken detailed balance in the absence of observable currents", *Nature Communications* 10(1) (2019), 3542, <https://doi.org/10.1038/s41467-019-11051-w> (open-access text in PMC6684597): section "Irreversibility in semi-Markov processes" and Methods sections "Semi-Markov processes, waiting time distributions and steady states" (Eqs. (14)–(20)) and "Irreversibility in semi-Markov processes" (Eqs. (33)–(41)).
