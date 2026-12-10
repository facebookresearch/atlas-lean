# Explosivity of reaction networks in compartments

This page asks when a reaction network run inside a varying population of interacting compartments can make infinitely many transitions in a finite time. It compares this with the same chemistry run in a single compartment.

**Model (RNIC).** A *reaction network within interacting compartments* $\mathcal{T} = (\mathcal{S}_\kappa, \mathcal{C}_\kappa, \mu)$ consists of a stochastic reaction network $\mathcal{S}_\kappa$, run independently inside each of a varying number of compartments, together with compartment dynamics $\mathcal{C}_\kappa$. The network $\mathcal{S}_\kappa$ is a continuous-time Markov chain on $\mathbb{Z}^d_{\ge 0}$ with mass-action rates: a reaction $\nu \to \nu'$ with rate constant $\kappa_{\nu\to\nu'}$ fires in state $x$ at rate $\kappa_{\nu\to\nu'}\prod_{j=1}^d \binom{x_j}{\nu_j}$ and moves the state to $x + \nu' - \nu$. In $\mathcal{C}_\kappa$, compartments arrive at rate $\kappa_I$ (inflow) with initial content drawn from a law $\mu$ on $\mathbb{Z}^d_{\ge 0}$, and each compartment exits at rate $\kappa_E$. Pairs of compartments merge at rate $\kappa_C$ (adding contents), and a compartment fissions at rate $\kappa_F$ (splitting contents, with each molecule going to one of the two new compartments uniformly at random).

For a continuous-time Markov chain on a countable state space, let $\tau_m$ be the time of its $m$-th transition and let $\tau_\infty = \lim_{m\to\infty}\tau_m$. The chain *explodes* if $\tau_\infty < \infty$. It is *explosive* if, from some initial state, it explodes with positive probability. The network $\mathcal{S}_\kappa$ is explosive when its Markov chain is explosive, and $\mathcal{T}$ is explosive when the Markov chain of the whole model is explosive.

**Theorem.** $\mathcal{T}$ is explosive iff the single-compartment network $\mathcal{S}_\kappa$ is explosive.

## Sources

- D. F. Anderson and A. S. Howells, "Stochastic reaction networks within interacting compartments", *Bulletin of Mathematical Biology* 85(10) (2023), 87, Theorem 3.3, <https://doi.org/10.1007/s11538-023-01185-w> (preprint arXiv:2303.14093).
