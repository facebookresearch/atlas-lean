# Positive recurrence with coagulation and exit

This page studies a compartment model with content-dependent fragmentation, compartment exit and compartment coagulation. It asks when this model has a positive recurrent state, so that the population of compartments settles to a stationary regime. It also asks which states belong to that recurrent class.

**Setting.** A population of compartments (cells, vesicles) is modelled as a continuous-time Markov chain. Inside each compartment, molecular counts $x\in\mathbb Z_{\ge0}^d$ of $d$ species evolve independently by a stochastic mass-action reaction network $\mathcal C$. A reaction $\nu\to\nu'$ of $\mathcal C$ moves $x$ to $x+\nu'-\nu$ at rate $\lambda_{\nu\to\nu'}(x)=\kappa_{\nu\to\nu'}\prod_{j=1}^d\binom{x_j}{\nu_j}$, with rate constant $\kappa_{\nu\to\nu'}\ge0$. The generator $\mathcal A$ of $\mathcal C$ acts on $f:\mathbb Z_{\ge0}^d\to\mathbb R$ by $\mathcal Af(x)=\sum_{\nu\to\nu'}\lambda_{\nu\to\nu'}(x)\big(f(x+\nu'-\nu)-f(x)\big)$. For $w\in\mathbb R^d_{>0}$, $\mathcal A(w\cdot x)$ is $\mathcal Af(x)$ for the linear function $f(x)=w\cdot x=\sum_jw_jx_j$.

Compartments also undergo the following reactions:

- *inflow* $0\to C$ at rate $\kappa_I$, the new compartment's contents drawn from a distribution $\mu$ on $\mathbb Z_{\ge0}^d$;
- *exit* $C\to0$ at rate $\kappa_E$ per compartment, deleting its contents;
- *coagulation* $2C\to C$ at rate $\kappa_C$ per pair, contents added;
- **content-dependent fragmentation** $C\to2C$ at rate $\kappa_F S_C$, proportional to the copy number $S_C$ of a designated species $S$ in the compartment.

In fragmentation, the contents are split between two daughters by a distribution $\psi$. A parent with contents $x$ gives daughters with contents $y$ and $x-y$ with probability $\psi(x,y)$, and $\psi(x,y)$ is zero when $y_j>x_j$ for some $j$. The rate constants $\kappa_I,\kappa_E,\kappa_C,\kappa_F$ are non-negative.

The coarse-grained state records how many compartments have each content vector. The Markov chain of this state is the compartment model. Let $\lambda=\sum_x\mu(x)\sum_jx_j$ be the mean molecular content of an inflowing compartment.

A state is *positive recurrent* if the chain started there returns to it with probability one and with finite expected return time. A state is *transient* if the chain returns to it with probability less than one. The *empty state* has no compartments. A state is *reachable* from another if the chain started at the second visits it with positive probability. The *positive recurrent class* is the set of states reachable from the empty state.

**Theorem.** Suppose $\sup_x\mathcal A(w\cdot x)<\infty$ for some $w\in\mathbb R^d_{>0}$, $\lambda<\infty$, $\kappa_C>0$ and $\kappa_E>0$. Then the empty state (no compartments) is positive recurrent, every state reachable from it is positive recurrent, and every other state is transient and reaches the positive recurrent class in finite expected time.

## Expansion

For recurrence, exit at rate $\kappa_E$ per compartment and coagulation at rate $\kappa_C$ per pair together outpace linear fragmentation when internal production is bounded.

## Sources

- D. F. Anderson, A. S. Howells, D. Rojas La Luz, "Stochastic reaction networks within interacting compartments with content-dependent fragmentation", *Bulletin of Mathematical Biology* 88(7) (2026), 106, Theorem 4.1, <https://doi.org/10.1007/s11538-026-01659-7> (preprint arXiv:2511.10223).
