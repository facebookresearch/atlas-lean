# Smooth ambiguity representation theorem

*Setting.* Let $\Omega$ be a separable metric space with Borel $\sigma$-algebra $\mathcal A$, and let $S = \Omega \times (0, 1]$ carry the product $\sigma$-algebra $\Sigma = \mathcal A \otimes \mathcal B_1$, where $\mathcal B_1$ is the Borel $\sigma$-algebra of $(0, 1]$. Consequences form an interval $C \subseteq \mathbb R$ containing $[-1, 1]$. Given a preference $\succsim$ on acts $f : S \to C$, $\mathcal F$ is the set of $\Sigma$-measurable acts bounded for $\succsim$ (each $\{s : f(s) \succsim x\}$ is in $\Sigma$, and $x' \succsim f \succsim x''$ for some consequences $x', x''$). A *lottery* is a Riemann-integrable act depending only on the coordinate in $(0, 1]$; $L$ is the set of lotteries. With $\lambda$ Lebesgue measure on $(0, 1]$, $\Delta$ is the set of countably additive probabilities $\pi$ on $\Sigma$ with $\pi(A \times B) = \pi(A \times (0, 1])\,\lambda(B)$, carrying the vague topology (the coarsest making $\pi \mapsto \int \psi\, d\pi$ continuous for every bounded continuous $\psi$ on $S$) and its Borel $\sigma$-algebra $\sigma(\Delta)$. A *second-order act* is a bounded $\sigma(\Delta)$-measurable map $\Delta \to C$, and $\succsim_2$ is a preference on second-order acts.

The assumptions are:

1. There is a unique continuous strictly increasing $u : C \to \mathbb R$ with $u(0) = 0$, $u(1) = 1$ such that for lotteries $f, g$, $f \succsim g$ iff $\int_{(0,1]} u(f(r))\, dr \ge \int_{(0,1]} u(g(r))\, dr$.
2. There are a countably additive probability $\mu$ on $\sigma(\Delta)$ with $0 < \mu(J) < 1$ for some $J \in \sigma(\Delta)$ and a continuous strictly increasing $v : C \to \mathbb R$ such that $f \succsim_2 g$ iff $\int_\Delta v(f(\pi))\, d\mu \ge \int_\Delta v(g(\pi))\, d\mu$; $\mu$ is unique and $v$ unique up to positive affine transformations.
3. For acts $f, g \in \mathcal F$, $f \succsim g$ iff $f^2 \succsim_2 g^2$, where $f^2(\pi)$ is the certainty equivalent (under Assumption 1) of a lottery whose distribution equals the distribution $\pi \circ f^{-1}$ of consequences induced by $f$ and $\pi$.

**Theorem.** Under Assumptions 1–3, with $U = u(C)$, there is a continuous strictly increasing $\varphi : U \to \mathbb R$ such that $f \succsim_2 g$ iff $\int_\Delta \varphi(u(f(\pi)))\, d\mu \ge \int_\Delta \varphi(u(g(\pi)))\, d\mu$ for second-order acts $f, g$, and $\succsim$ is represented on $\mathcal F$ by

$$V(f) = \int_\Delta \varphi\Big(\int_S u(f(s))\, d\pi(s)\Big)\, d\mu(\pi).$$

Given $u$, a $\varphi$ with both properties is unique up to positive affine transformations; if $\tilde u = \alpha u + \beta$ with $\alpha > 0$, the associated $\tilde\varphi$ satisfies $\tilde\varphi(\alpha y + \beta) = \varphi(y)$ for $y \in U$.

The representation of $\succsim$ on $\mathcal F$ alone does not determine $\varphi$: if only lotteries are bounded for $\succsim$, then $\int_S u(f(s))\, d\pi(s)$ is the same for every $\pi \in \Delta$ when $f \in \mathcal F$, and every continuous strictly increasing function on $U$ represents $\succsim$ on $\mathcal F$ in this way.

## Expansion

Statement prerequisites:

- [Utility representation of a preference](../../ordinal-utility-representation/represents.md)

Proof prerequisites:

- [Inverse transform sampling](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/inverse-transform-sampling/map-cdf-quantile-restrict-icc.md)

## Sources

- P. Klibanoff, M. Marinacci and S. Mukerji, "A smooth model of decision making under ambiguity", *Econometrica* 73(6) (2005), 1849–1892, <https://doi.org/10.1111/j.1468-0262.2005.00640.x>, Section 2.1 (state space, acts, lotteries, $\Delta$ and its vague topology, Definition 1), Section 2.2 (Assumptions 1–3, Lemma 1, Notation 1, Definition 2), Section 2.3 (Notation 2, Theorem 1 with equation (2)). The proof of Theorem 1 (Section 2.3) combines Assumptions 2 and 3, writes $v = \varphi \circ u$ on certainty equivalents, and evaluates certainty equivalents through the lottery acts of Lemma 1, which the appendix builds by inverse transform sampling; Lemma 5 (measurability of $\pi \mapsto \int \psi\, d\varphi(\pi)$, citing a standard measurability result for the vague topology) makes the integrals well defined.
