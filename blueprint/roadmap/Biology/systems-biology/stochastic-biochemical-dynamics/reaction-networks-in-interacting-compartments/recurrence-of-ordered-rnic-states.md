# Recurrence of ordered RNIC states

This page asks which states of the full, ordered representation of a reaction network within interacting compartments are recurrent or positive recurrent. In this representation the contents of each compartment are listed in order. It treats the case where the model is non-explosive and compartments exit at a positive rate.

**Model (RNIC).** A *reaction network within interacting compartments* $\mathcal{T} = (\mathcal{S}_\kappa, \mathcal{C}_\kappa, \mu)$ consists of a stochastic reaction network $\mathcal{S}_\kappa$, run independently inside each of a varying number of compartments, together with compartment dynamics $\mathcal{C}_\kappa$. The network $\mathcal{S}_\kappa$ is a continuous-time Markov chain on $\mathbb{Z}^d_{\ge 0}$ with mass-action rates: a reaction $\nu \to \nu'$ with rate constant $\kappa_{\nu\to\nu'}$ fires in state $x$ at rate $\kappa_{\nu\to\nu'}\prod_{j=1}^d \binom{x_j}{\nu_j}$ and moves the state to $x + \nu' - \nu$. In $\mathcal{C}_\kappa$, compartments arrive at rate $\kappa_I$ (inflow) with initial content drawn from a law $\mu$ on $\mathbb{Z}^d_{\ge 0}$, and each compartment exits at rate $\kappa_E$. Pairs of compartments merge at rate $\kappa_C$ (adding contents), and a compartment fissions at rate $\kappa_F$ (splitting contents). The number of compartments is by itself the Markov chain $\mathcal{C}_\kappa$ on $\mathbb{Z}_{\ge 0}$. This chain moves from $m$ to $m+1$ at rate $\kappa_I + \kappa_F m$, and from $m$ to $m-1$ at rate $\kappa_E m + \kappa_C m(m-1)/2$.

In the *full (ordered) representation*, the state is the tuple $(x_1,\dots,x_k)$ of the contents $x_i \in \mathbb{Z}^d_{\ge 0}$ of the $k$ compartments present, in order. An arriving compartment is placed at the end of the tuple. An exiting compartment is deleted and the others are re-indexed. A merger places the combined contents in the compartment with the lower index and deletes the other one. A fission deletes the chosen compartment and appends its two daughters at the end. The *empty vector* $()$ is the state with no compartments.

A continuous-time Markov chain *explodes* if it makes infinitely many transitions in a finite time. It is *non-explosive* if from no initial state it explodes with positive probability. For a state $y$, let $T_y$ be the first time the chain arrives at $y$ (after it has left $y$, if it starts there). The state $y$ is *recurrent* if, started from $y$, the chain returns to $y$ with probability one. It is *positive recurrent* if, in addition, the expected return time $\mathbb{E}_y[T_y]$ is finite. A state $y$ is *reachable* from $x$ if, started from $x$, the chain reaches $y$ with positive probability.

**Theorem.** If $\mathcal{T}$ is non-explosive and $\kappa_E > 0$, then in the full (ordered) representation of the contents a state $(x_1,\dots,x_k)$ is recurrent (respectively positive recurrent) iff it is reachable from the empty vector $()$ and the compartment number $k$ is recurrent (respectively positive recurrent) for $\mathcal{C}_\kappa$.

## Expansion

Exit at positive rate makes the empty state reachable from everywhere, so the chemistry cannot keep the chain away from it longer than the compartment process allows. Recurrence of the whole system therefore reduces to recurrence of the compartment count.

## Sources

- D. F. Anderson and A. S. Howells, "Stochastic reaction networks within interacting compartments", *Bulletin of Mathematical Biology* 85(10) (2023), 87, Section 4, theorem on recurrence of the simulation (ordered) representation, <https://doi.org/10.1007/s11538-023-01185-w> (preprint arXiv:2303.14093).
