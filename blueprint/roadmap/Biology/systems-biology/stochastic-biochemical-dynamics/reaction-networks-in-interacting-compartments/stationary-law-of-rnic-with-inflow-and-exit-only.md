# Stationary law of RNIC with inflow and exit only

This page gives the long-run law of a reaction network within compartments when compartments only arrive and exit, and never merge or split. The question is the stationary distribution of the number of compartments and of their contents.

**Model (RNIC).** A *reaction network within interacting compartments* $\mathcal{T} = (\mathcal{S}_\kappa, \mathcal{C}_\kappa, \mu)$ consists of a stochastic reaction network $\mathcal{S}_\kappa$, run independently inside each of a varying number of compartments, together with compartment dynamics $\mathcal{C}_\kappa$. The network $\mathcal{S}_\kappa$ is a continuous-time Markov chain on $\mathbb{Z}^d_{\ge 0}$ with mass-action rates: a reaction $\nu \to \nu'$ with rate constant $\kappa_{\nu\to\nu'}$ fires in state $x$ at rate $\kappa_{\nu\to\nu'}\prod_{j=1}^d \binom{x_j}{\nu_j}$ and moves the state to $x + \nu' - \nu$. In $\mathcal{C}_\kappa$, compartments arrive at rate $\kappa_I$ (inflow) with initial content drawn from a law $\mu$ on $\mathbb{Z}^d_{\ge 0}$, and each compartment exits at rate $\kappa_E$. Pairs of compartments merge at rate $\kappa_C$ (adding contents), and a compartment fissions at rate $\kappa_F$ (splitting contents). The *coarse-grained* state $N = (n_x)_{x \in \mathbb{Z}^d_{\ge 0}}$ counts the compartments with content $x$, and $\|N\|_{\ell^1} = \sum_x n_x$ is the number of compartments.

A continuous-time Markov chain is *non-explosive* if from no initial state it makes infinitely many transitions in a finite time with positive probability. A *stationary distribution* of the coarse-grained model is a probability law $\pi$ on coarse-grained states with $\pi Q = 0$, where $Q$ is the transition rate matrix of $N$.

**Theorem.** Suppose $\mathcal{S}_\kappa$ is non-explosive (equivalently, $\mathcal{T}$ is), $\kappa_F = \kappa_C = 0$ and $\kappa_E > 0$. Let $P_\mu(x,t)$ be the probability that $\mathcal{S}_\kappa$ started from $\mu$ is in state $x$ at time $t$, and

$$\alpha(x) = \int_0^\infty P_\mu(x,t)\,\kappa_E e^{-\kappa_E t}\,dt .$$

Then the unique stationary distribution of the coarse-grained model is

$$\pi(n) = \left(\prod_{x\in\mathbb{Z}^d_{\ge 0}} \frac{\alpha(x)^{n_x}}{n_x!}\right) e^{-\kappa_I/\kappa_E}\left(\frac{\kappa_I}{\kappa_E}\right)^{\|n\|_{\ell^1}},$$

that is, the number of compartments is Poisson$(\kappa_I/\kappa_E)$ and, given it, the contents are i.i.d. with law $\alpha$: the law of the chemistry at an independent exponential$(\kappa_E)$ age.

## Expansion

In the inflow–exit case compartments form an $M/M/\infty$ queue whose customers carry independent copies of the chemistry. By stationarity of the queue, the ages of compartments present are i.i.d. exponential$(\kappa_E)$, so contents are mixtures of $P_\mu(\cdot, t)$ over exponential ages, and Poisson thinning by content gives the product form. One checks $\pi Q = 0$ directly.

## Sources

- D. F. Anderson and A. S. Howells, "Stochastic reaction networks within interacting compartments", *Bulletin of Mathematical Biology* 85(10) (2023), 87, Theorem 5.1, <https://doi.org/10.1007/s11538-023-01185-w> (preprint arXiv:2303.14093).
