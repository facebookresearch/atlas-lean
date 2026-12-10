# Non-explosivity under a linear Lyapunov bound

This page asks when a population of compartments makes only finitely many transitions in finite time. The contents of each compartment follow a reaction network, and each compartment fragments at a rate proportional to the count of one species inside it. The page gives a sufficient condition in terms of a linear function of the contents of one compartment.

**Setting.** A population of compartments (cells, vesicles) is modelled as a continuous-time Markov chain. Inside each compartment, molecular counts $x\in\mathbb Z_{\ge0}^d$ of $d$ species evolve independently by a stochastic mass-action reaction network $\mathcal C$. A reaction $\nu\to\nu'$ of $\mathcal C$ moves $x$ to $x+\nu'-\nu$ at rate $\lambda_{\nu\to\nu'}(x)=\kappa_{\nu\to\nu'}\prod_{j=1}^d\binom{x_j}{\nu_j}$, with rate constant $\kappa_{\nu\to\nu'}\ge0$. The generator $\mathcal A$ of $\mathcal C$ acts on $f:\mathbb Z_{\ge0}^d\to\mathbb R$ by $\mathcal Af(x)=\sum_{\nu\to\nu'}\lambda_{\nu\to\nu'}(x)\big(f(x+\nu'-\nu)-f(x)\big)$. For $w\in\mathbb R^d_{>0}$, $\mathcal A(w\cdot x)$ is $\mathcal Af(x)$ for the linear function $f(x)=w\cdot x=\sum_jw_jx_j$.

Compartments also undergo the following reactions:

- *inflow* $0\to C$ at rate $\kappa_I$, the new compartment's contents drawn from a distribution $\mu$ on $\mathbb Z_{\ge0}^d$;
- *exit* $C\to0$ at rate $\kappa_E$ per compartment, deleting its contents;
- *coagulation* $2C\to C$ at rate $\kappa_C$ per pair, contents added;
- **content-dependent fragmentation** $C\to2C$ at rate $\kappa_F S_C$, proportional to the copy number $S_C$ of a designated species $S$ in the compartment.

In fragmentation, the contents are split between two daughters by a distribution $\psi$. A parent with contents $x$ gives daughters with contents $y$ and $x-y$ with probability $\psi(x,y)$, and $\psi(x,y)$ is zero when $y_j>x_j$ for some $j$. The rate constants $\kappa_I,\kappa_E,\kappa_C,\kappa_F$ are non-negative.

The coarse-grained state records how many compartments have each content vector. The Markov chain of this state is the compartment model. Let $\lambda=\sum_x\mu(x)\sum_jx_j$ be the mean molecular content of an inflowing compartment.

The compartment model is *explosive* if, from some initial state, it makes infinitely many transitions in a finite time with positive probability. It is *not explosive* otherwise. In the theorem, $c$ and $d$ are positive constants, and this $d$ is not the number of species.

**Theorem.** If there are $w\in\mathbb R^d_{>0}$ and $c,d>0$ with $\mathcal A(w\cdot x)\le c\,(w\cdot x)+d$ for all $x$, then the compartment model is not explosive.

## Expansion

Non-explosivity is proved with the Lyapunov function $\sum_{\text{compartments}}w\cdot x+\#\text{compartments}$. Fragmentation and coagulation conserve total content, exit removes it, and inflow adds at most $\lambda$ on average. So a linear growth bound for the internal chemistry carries over.

## Sources

- D. F. Anderson, A. S. Howells, D. Rojas La Luz, "Stochastic reaction networks within interacting compartments with content-dependent fragmentation", *Bulletin of Mathematical Biology* 88(7) (2026), 106, Theorem 3.1, <https://doi.org/10.1007/s11538-026-01659-7> (preprint arXiv:2511.10223).
