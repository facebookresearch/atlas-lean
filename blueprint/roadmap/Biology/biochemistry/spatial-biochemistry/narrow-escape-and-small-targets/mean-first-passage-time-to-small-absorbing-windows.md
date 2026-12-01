# Mean first passage time to small absorbing windows

Let $\Omega \subset \mathbb{R}^2$ be a bounded domain with smooth boundary and positive area. As explicit page domains,
take $N\ge1$ and each window to be a boundary arc of positive length. Split the boundary as $\partial\Omega = \partial\Omega_a \cup \partial\Omega_r$, where the absorbing part $\partial\Omega_a$ is a finite union of disjoint windows $\partial\Omega_{\varepsilon_1}, \dots, \partial\Omega_{\varepsilon_N}$ and the rest $\partial\Omega_r$ is reflecting. For a Brownian particle with diffusion coefficient $D > 0$ started at $x \in \Omega$, reflected at $\partial\Omega_r$ and absorbed at $\partial\Omega_a$, let $\tau = \inf\{t > 0 : X(t) \in \partial\Omega_a\}$.

**Definition.** The *mean first passage time* (MFPT) is $v(x) = \mathbb{E}[\tau \mid X(0) = x]$, characterized as the solution of the mixed Dirichlet–Neumann problem

$$\Delta v = -\frac{1}{D} \quad \text{in } \Omega, \qquad v = 0 \quad \text{on } \partial\Omega_a, \qquad \partial_n v = 0 \quad \text{on } \partial\Omega_r,$$

with $\partial_n$ the outward normal derivative. The *average MFPT* is its mean over a uniformly distributed starting point,

$$\bar v = \frac{1}{|\Omega|}\int_\Omega v(x)\,dx .$$

The *narrow escape problem* is the study of $v$ and $\bar v$ when the windows are arcs of length $\varepsilon l_j$ with $\varepsilon \to 0$; since $v$ diverges in this limit, it is a singular perturbation problem.

## Context

This is the setting of the planar narrow-escape page in this folder. The characterization of the MFPT by the boundary value problem is the classical backward-equation identity recalled in the source, not a result of that paper. The three-dimensional analogue is not stated on this page.

## Depends on

None.

## Proof depends on

None.

## Expansion

Further prerequisites are reflected Brownian motion in a smooth bounded domain and the backward-equation identity
between the expected hitting time and the mixed boundary problem; no existence proof for that stochastic construction
is supplied on this page.

## Sources

- S. Pillay, M. J. Ward, A. Peirce and T. Kolokolnikov, "An asymptotic analysis of the mean first passage time for narrow escape problems: Part I: Two-dimensional domains", *Multiscale Modeling & Simulation* 8(3) (2010), 803–835, <https://doi.org/10.1137/090752511>; author-hosted copy of the published version read, Eqs. (1.1)–(1.2) (journal pages 803–804, read from the typeset copy).
