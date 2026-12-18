# Snapping out Brownian motion

Let $G = (-\infty, 0^-] \cup [0^+, +\infty)$, the real line with the origin doubled into two distinct points $0^-$ and $0^+$ (the two sides of a barrier), and fix a permeability parameter $\kappa > 0$.

**Definition (Lejay 2016, Definition 1).** The *snapping out Brownian motion* (SNOB) is the strong Markov process on $G$ obtained by the piecing-out procedure from elastic Brownian motion on a half-line: started at $x \in G$, it moves as a Brownian motion reflected at the barrier on the side of $x$, with $L_t$ its symmetric local time at the barrier (the normalization of the source's Section 2, in which elastic Brownian motion with parameter $\kappa$ is reflected Brownian motion killed when $L_t$ exceeds an independent exponential random variable with parameter $\kappa$); at the successive times when $L_t$ exceeds $u_k$, where $u_0 = 0$ and the increments $u_k - u_{k-1}$ are independent exponential random variables with parameter $\kappa$, it is reborn at $0^+$ or $0^-$ with probability $\tfrac12$ each.

The parameter $\kappa$ is that of the source's Definition 1 and Proposition 1. The source's introductory description (its p. 3) states the rebirth threshold with parameter $2\kappa$ and the sign-change threshold with parameter $\kappa$; this page follows Definition 1.

## Remarks

Background from the source, not part of the definition.

Equivalently its sign changes when $L_t$ exceeds $s_k$, with $s_0 = 0$ and independent increments $s_k - s_{k-1} \sim \mathrm{Exp}(\kappa/2)$. Its modulus $|X|$ is a reflected Brownian motion.

**Characterization (Lejay 2016, Proposition 1).** The resolvent $(G_\alpha)_{\alpha > 0}$ of the SNOB solves, for every bounded continuous $f$ on $G$ vanishing at infinity,

$$\left(\alpha - \tfrac12\Delta\right)G_\alpha f = f \ \text{on } G, \qquad \nabla G_\alpha f(0^+) = \nabla G_\alpha f(0^-), \qquad \frac{\kappa}{2}\bigl(G_\alpha f(0^+) - G_\alpha f(0^-)\bigr) = \nabla G_\alpha f(0),$$

so the process represents diffusion across a semi-permeable barrier: the flux is continuous and the jump of the density is proportional to the flux.

## Context

The source also relates the SNOB to diffusions with a thin layer around the barrier and gives a simulation scheme; neither is stated here. The construction is motivated by diffusion across semi-permeable barriers, for example in brain imaging or in chemistry.

## Depends on

- [Elastic Brownian motion on a half-line](elastic-brownian-motion-on-a-half-line.md)

## Proof depends on

- [Strong Markov property of elastic Brownian motion](elastic-brownian-motion-strong-markov-property.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Expansion

- Define the piecing-out of a right-continuous strong Markov process with lifetime $k$ and an instantaneous distribution $\mu$ for rebirth: on a countable product of copies of its [probability space](../../../../Probability/foundations/probability-measures/is-probability-measure.md) and state space, the new process follows the first copy on $[0,k)$, is then reborn at a point drawn from $\mu$ and follows the next copy from there until that copy's lifetime, and so on (Lejay, 2016, Section 3, pp. 5–6).
- Prove that piecing out elastic Brownian motion with rebirth at $0^+$ and $0^-$ yields a strong Markov process on $G$ (the case of the piecing-out theorem stated without proof in Lejay, 2016, Section 3, Theorem 1, p. 6, which credits it to N. Ikeda, M. Nagasawa and S. Watanabe, *A construction of Markov processes by piecing out*, Proc. Japan Acad. 42 (1966), 370–375; Lejay's Definition 1 applies it to elastic Brownian motion).

[Tanaka's formula for Brownian motion at a fixed level](../../../../Probability/stochastic-calculus/it-s-formula/tanaka-formula-for-brownian-motion-at-a-fixed-le.md)
provides a related local-time construction for real Brownian motion, not by itself the boundary-local-time
normalization or elastic process used here.

## Sources

- A. Lejay, "The snapping out Brownian motion", *The Annals of Applied Probability* 26 (2016), 1727–1742, <https://doi.org/10.1214/15-AAP1131>. Edition used: the IMS electronic reprint of the published article, posted as arXiv:1606.08230v1, with the reprint's pagination: the introduction (p. 3), elastic Brownian motion and its local time (Section 2, pp. 4–5), Theorem 1, Definition 1 and Proposition 1 with its proof (pp. 6–8, including the statement that $|X|$ has the distribution of a reflected Brownian motion).
