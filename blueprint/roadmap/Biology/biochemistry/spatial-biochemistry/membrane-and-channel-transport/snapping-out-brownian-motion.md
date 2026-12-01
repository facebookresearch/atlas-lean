# Snapping out Brownian motion

Let $G = (-\infty, 0^-] \cup [0^+, +\infty)$, the real line with the origin doubled into two distinct points $0^-$ and $0^+$ (the two sides of a barrier), and fix a permeability parameter $\kappa > 0$.

**Definition (Lejay 2016, Definition 1).** The *snapping out Brownian motion* (SNOB) is the strong Markov process on $G$ obtained by the piecing-out procedure from elastic Brownian motion on a half-line: started at $x \in G$, it moves as a Brownian motion reflected at the barrier on the side of $x$, with local time $L_t$ at the barrier; at the successive times when $L_t$ exceeds $u_k$, where $u_0 = 0$ and the increments $u_k - u_{k-1}$ are independent exponential random variables with parameter $\kappa$, it is reborn at $0^+$ or $0^-$ with probability $\tfrac12$ each. Equivalently its sign changes when $L_t$ exceeds $s_k$, with $s_0 = 0$ and independent increments $s_k - s_{k-1} \sim \mathrm{Exp}(\kappa/2)$. Its modulus $|X|$ is a reflected Brownian motion.

**Characterization (Lejay 2016, Proposition 1).** The resolvent $(G_\alpha)_{\alpha > 0}$ of the SNOB solves, for every bounded continuous $f$ on $G$ vanishing at infinity,

$$\left(\alpha - \tfrac12\Delta\right)G_\alpha f = f \ \text{on } G, \qquad \nabla G_\alpha f(0^+) = \nabla G_\alpha f(0^-), \qquad \frac{\kappa}{2}\bigl(G_\alpha f(0^+) - G_\alpha f(0^-)\bigr) = \nabla G_\alpha f(0),$$

so the process represents diffusion across a semi-permeable barrier: the flux is continuous and the jump of the density is proportional to the flux.

The parameter $\kappa$ is that of the source's Definition 1 and Proposition 1. The source's introductory description (its p. 3) states the rebirth threshold with parameter $2\kappa$ and the sign-change threshold with parameter $\kappa$; this page follows Definition 1.

## Context

The source also proves (its Theorem 2) that a process $Z^\varepsilon$, built by piecing out a diffusion $X^\varepsilon$ with a thin layer around the barrier, converges in distribution to the SNOB in the Skorokhod topology as $\varepsilon \to 0$, and it provides a simulation scheme. The construction is motivated by diffusion across semi-permeable barriers, for example in brain imaging or in chemistry.

## Depends on

None.

## Proof depends on

None.

## Expansion

Missing prerequisites are elastic (partially reflected) Brownian motion on a half-line and the piecing-out theorem
for Markov processes (the source's Theorem 1, from earlier work). [Tanaka's formula for Brownian motion at a fixed level](../../../../Probability/stochastic-calculus/it-s-formula/tanaka-formula-for-brownian-motion-at-a-fixed-le.md)
provides a related local-time construction for real Brownian motion, not by itself the boundary-local-time
normalization or elastic process used here. The characterization uses the strong Markov property and the source's
resolvent computation.

## Sources

- A. Lejay, "The snapping out Brownian motion", *The Annals of Applied Probability* 26 (2016), 1727–1742, <https://doi.org/10.1214/15-AAP1131>. Edition read: the IMS electronic reprint of the published article, posted as arXiv:1606.08230v1 (with reprint pagination), Sections 1, 3–5 (Theorem 1, Definition 1, Proposition 1 and Theorem 2), with the title page, the introduction, Definition 1, Proposition 1 and Theorem 2 read from the typeset PDF pages 1, 3, 6–7 and 9.
