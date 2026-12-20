# Blind calibration of disk Poisson profiles

On one labeled sensor circle observe a finite family of positive continuous functions $H_j(s)$, one for each labeled pole. As a **model hypothesis**, suppose

$$H_j(s)=a_j G(s)P(z_j,\beta(s)),\qquad P(z,\xi)=\frac{1-|z|^2}{|\xi-z|^2}.$$

Here $z_j$ lies in the open unit disk, $a_j>0$ is an unknown strength, $G>0$ is an unknown continuous gain shared by all channels, and $\beta$ is an unknown homeomorphism from the sensor circle onto the unit circle, of either orientation. Values with the same sensor label are paired across all channels. These are pointwise profiles, not known densities in a measured arclength coordinate. No derivative of $\beta$ or normalization of $G$ is assumed.

Let $M_{ij},m_{ij}$ be the maximum and minimum of $\log(H_j/H_i)$. Their midpoint is $\log(a_j/a_i)$ and their half-difference is the hyperbolic distance $d(z_i,z_j)$, with $d(0,r)=2\operatorname{artanh}r$. If two poles are distinct, the complete family determines **every** pole, all strengths, $G$ and $\beta$ up to a common disk isometry (allowing reflection) and a common strength scale. If all poles coincide, the relative strengths remain determined but the registration $\beta$ is arbitrary.

Normalize by sending two fixed labeled distinct poles to $0$ and $r>0$, choosing increasing boundary orientation and fixing the first strength to one. Fix $0<r_0\le r_1<1$ and compare two families satisfying the model on the same sensor circle, normalized with the same pair, with $r_0\le r\le r_1$ in both, and with $\max_j\|\log H_j-\log\widetilde H_j\|_\infty\le\epsilon$. There are $C,\epsilon_0>0$ depending only on $r_0,r_1$ such that for $\epsilon\le\epsilon_0$ the two angular registrations differ uniformly by at most $C\sqrt\epsilon$. The exponent $1/2$ cannot be improved for two poles. If moreover a third pole satisfies $|z_3|\le r_2<1$ and $|\operatorname{Im}z_3|\ge b_0>0$ in both normalized configurations, the bound improves to $C'\epsilon$ for $\epsilon\le\epsilon_0'$, with $C',\epsilon_0'$ depending only on $r_0,r_1,r_2,b_0$. No derivative bound on the sensor homeomorphism is assumed.

## Depends on

- [Poisson Kernel eq of mem sphere](../poisson-integral-formula-on-a-disc/poisson-kernel-eq-of-mem-sphere.md): the explicit Poisson kernel $P(z,\xi)=(1-|z|^2)/|\xi-z|^2$ of the unit circle.

## Proof depends on

- [Schwarz–Pick lemma](../../complex-analysis/geometric-function-theory/schwarz-pick-lemma/schwarz-pick.md): invariance of the hyperbolic distance $d$ under disk automorphisms.

## Expansion

This page keeps the strength and distance formulas and the identifiability up to a common disk isometry and strength scale. A good expansion gives each other result its own planned page depending on this one:

- the necessary and sufficient test for a family of positive continuous profiles to satisfy the model;
- the $\sqrt\epsilon$ bound for the angular registration with two poles, with its sharpness;
- the $\epsilon$ bound with a third pole off the anchoring diameter.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=238), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229, for the disk Poisson kernel and its integral formula. The multiplicative observation model is a hypothesis; the calibration, range, isometry ambiguity and stability bounds are deductions here.
