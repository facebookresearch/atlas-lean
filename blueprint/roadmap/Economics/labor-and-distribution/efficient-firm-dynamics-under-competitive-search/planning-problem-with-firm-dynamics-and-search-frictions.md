
# Planning problem for a frictional labor market with firm dynamics

Time is discrete. A unit mass of infinitely lived, risk-neutral workers discount with factor $\beta \in (0, 1)$; an unemployed worker receives income $b \ge 0$. A firm with $L \ge 0$ workers, idiosyncratic productivity $x \in X$ and aggregate productivity $z \in Z$ produces $x z F(L)$, where $F \colon [0, \infty) \to \mathbb R$ is continuous, strictly increasing and strictly concave, twice differentiable on $(0, \infty)$, with $F'(L) \to \infty$ as $L \to 0^+$ and $F'(L) \to 0$ as $L \to \infty$. The sets $X$ and $Z$ are finite, and $x$ and $z$ follow Markov chains on them with transition probabilities $\pi(x^+ \mid x)$ and $\psi(z^+ \mid z)$.

- *Entry, exit and quits.* Each existing firm pays an operating cost $f \ge 0$ per period. An entrant pays a setup cost $K(z)$ and draws its initial productivity $x_0$ with probability $\pi_0(x_0)$. Firms exit with probability at least $\delta_0 \in (0, 1]$, and workers separate with probability at least $s_0 \in [0, 1]$.
- *Recruiting.* A firm that posts $V \ge 0$ vacancies pays $C(V, L, xz)$, where $C$ is twice differentiable and output net of recruitment costs, $x z F(L) - C(V, L, xz)$, is strictly increasing in $(L, xz)$ and strictly concave in $(V, L)$. A vacancy is filled with probability $m$ when $\lambda(m)$ unemployed workers search per vacancy. Here $\lambda \colon [0, 1) \to [0, \infty)$ is the inverse of a matching function with values in $[0, 1)$; it is twice differentiable, strictly increasing and strictly convex, with $\lambda(0) = 0$, $\lambda'(0) \ge 1$ and $\lambda'(m) \to \infty$ as $m \to 1$.
- *Planner's choices.* Let $z^t = (z_0, \dots, z_t)$ be an aggregate history, with probability $\psi(z^t)$, and $x^a = (x_0, \dots, x_a)$ the idiosyncratic history of a firm of age $a$. For every $(x^a, z^t)$ the planner picks an exit probability $\delta(x^a, z^t) \in [\delta_0, 1]$, a separation rate $s(x^a, z^t) \in [s_0, 1]$, vacancies $V(x^a, z^t) \ge 0$ and a matching probability $m(x^a, z^t) \in [0, 1)$; for every $z^t$ it picks a mass of entrants $N_0(z^t) \ge 0$.
- *Laws of motion.* The mass $N(x^a, z^t)$ of firms of type $x^a$ and their common employment $L(x^a, z^t)$ evolve by

    $$N(x^{a+1}, z^{t+1}) = [1 - \delta(x^a, z^t)]\, \pi(x_{a+1} \mid x_a)\, N(x^a, z^t)$$

    and

    $$L(x^{a+1}, z^{t+1}) = [1 - s(x^a, z^t)]\, L(x^a, z^t) + m(x^a, z^t)\, V(x^a, z^t).$$

    Entrants have $N(x_0, z^t) = \pi_0(x_0) N_0(z^t)$ and $L(x_0, z^t) = 0$. The firms present at date $0$ and their employment are given.

- *Planning problem.* Maximize

    $$\sum_{t \ge 0,\, z^t} \beta^t \psi(z^t) \bigl\{ -K(z_t) N_0(z^t) + \sum_{a \ge 0,\, x^a} N(x^a, z^t) \bigl[ x_a z_t F(L) - b L - f - C(V, L, x_a z_t) \bigr] \bigr\},$$

    where $L$, $V$ stand for $L(x^a, z^t)$, $V(x^a, z^t)$, subject to the laws of motion and to the resource constraint

    $$\sum_{a \ge 0,\, x^a} N(x^a, z^t) \bigl[ L(x^a, z^t) + \lambda(m(x^a, z^t))\, V(x^a, z^t) \bigr] \le 1$$

    for every $z^t$.

## Expansion

Statement prerequisites:

None: the definition is stated directly in terms of real numbers, functions and finite Markov chains; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- L. Kaas and P. Kircher, "Efficient firm dynamics in a frictional labor market", *American Economic Review* 105(10):3030–3060, 2015, <https://doi.org/10.1257/aer.20131702> (version read: the authors' peer-reviewed accepted manuscript in the University of Edinburgh repository, <https://www.pure.ed.ac.uk/ws/files/19360210/Efficient_Firm_Dynamics.pdf>): Section 2.1 (the environment and footnote 10 on $\lambda$) and Section 2.3.1 (equations (9)–(13)). The source states $F$ as twice differentiable with $F'(0) = \infty$ and $F'(\infty) = 0$, which this page reads as the limits above. The source writes $m \in [0, 1]$ and $\lambda'(1) = \infty$; since $\lambda$ is the inverse of a matching function with values in $[0, 1)$ (footnote 10), this page takes $m \in [0, 1)$. The accepted manuscript's law of motion (9) also carries the factor $\psi(z_{t+1} \mid z_t)$; this page omits it, so that $N(x^a, z^t)$ is the mass of firms in the history $z^t$, as the objective, which weights history $z^t$ by $\psi(z^t)$, and the resource constraint in each history use it. The other version of the paper (its equation (15)) writes the law without that factor.
