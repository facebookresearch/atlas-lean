# Conformal radius computable with an oracle if and only if the Julia set is

Let $\theta$ be a real number and $P_\theta(z) = z^2 + e^{2\pi i\theta} z$. If $\theta$ is a Brjuno number, let $\Delta_\theta$ be its Siegel disk and $r(\theta)$ the conformal radius of $\Delta_\theta$; if $\theta$ is not a Brjuno number, set $r(\theta) = 0$. Let $J_\theta$ be the Julia set of $P_\theta$, that is, the boundary of the set of $z \in \mathbb{C}$ whose orbits under $P_\theta$ stay bounded.

An oracle for $\theta$ is a function $\phi$ returning dyadic approximations of $\theta$ with $|\phi(n) - \theta| < 2^{-n}$. The value $r(\theta)$ is computable with an oracle for $\theta$ if a single oracle Turing machine, given any such oracle, outputs approximations of $r(\theta)$ to within $2^{-n}$ on input $n$. The set $J_\theta$ is computable with an oracle for $\theta$ if a single oracle Turing machine, given any such oracle, outputs on input $m$ a finite union $C_m$ of closed balls with dyadic rational centers and radii with Hausdorff distance $d_H(J_\theta, C_m) < 2^{-m}$.

The conformal radius $r(\theta)$ is computable by a Turing machine with an oracle for $\theta$ if and only if the same is true for the Julia set $J_\theta$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Define the Siegel disk $\Delta_\theta$ of $P_\theta$ (Braverman and Yampolsky, Section 3).
- Define a Brjuno number (Braverman and Yampolsky, Section 3).
- Define the conformal radius of a pointed domain (Braverman and Yampolsky, Section 3).
- Prove that for a Brjuno number $\theta$, if $r(\theta)$ is computable by a Turing machine with an oracle for $\theta$, then so is the inner radius $\rho_\theta = \operatorname{dist}(0, \partial\Delta_\theta)$ (Braverman and Yampolsky, Lemma 6.2).
- Prove that for a Brjuno number $\theta$, if $\rho_\theta$ is computable by a Turing machine with an oracle for $\theta$, then so is $J_\theta$ (Braverman and Yampolsky, Lemma 6.3).
- Prove that if $U$ is a simply-connected bounded subdomain of $\mathbb{C}$ containing $0$ and $V \subset U$ is a simply-connected subdomain containing $0$ with $\partial V \subset B(\partial U, \varepsilon)$, then $r(U, 0) - r(V, 0) \leq 4\sqrt{r(U, 0)}\sqrt{\varepsilon}$ (used without proof in Braverman and Yampolsky, Lemma 3.21, citing Rohde and Zinsmeister).
- Prove that for such $U$ and $V$, $r(V, 0) \leq r(U, 0)\, F(\rho(V, 0)/\rho(U, 0))$ with $F(x) = 4x/(1+x)^2$, where $\rho(W, 0) = \operatorname{dist}(0, \partial W)$ is the inner radius (used without proof in Braverman and Yampolsky, Lemma 3.21).
- Prove that $J_\theta \subseteq \overline{B}(0, 2)$ for every real $\theta$ (Braverman and Yampolsky, proof of Corollary 3.22).
- Prove that for a Brjuno number $\theta$, if $J_\theta$ is computable with an oracle for $\theta$, then for every $\varepsilon > 0$ one can compute a simply-connected domain $V$ containing $0$, a finite union of dyadic balls, with $V \subset \Delta_\theta$ and $d_H(\partial V, \partial\Delta_\theta) < \varepsilon$ (Braverman and Yampolsky, proof of Corollary 3.22).
- Prove that the conformal radius $r(V, 0)$ of a simply-connected domain $V$ containing $0$ and given as a finite union of dyadic balls can be computed to any prescribed precision (used without proof in Braverman and Yampolsky, proof of Corollary 3.22, citing Bishop and Bridges).

## Sources

- M. Braverman and M. Yampolsky, "Computability of Julia sets", Moscow Mathematical Journal 8 (2008), no. 2, 185–231, https://doi.org/10.17323/1609-4514-2008-8-2-185-231; read in arXiv:math/0610340v2 (Theorem 6.4, Proposition 6.1 and Lemmas 6.2 and 6.3 in Section 6.1, and Lemma 3.21 and Corollary 3.22 in Section 3, of arXiv:math/0610340v2).
