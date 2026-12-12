# Benguria–Brezis–Lieb existence, uniqueness and negative-ion theorem for Thomas–Fermi–von Weizsäcker theory

Adding the von Weizsäcker gradient term to Thomas–Fermi theory gives a strictly convex density functional with a unique minimizer for every electron number up to a critical value $\lambda_c$, which exceeds the total nuclear charge, so negative ions bind; no minimizer exists above $\lambda_c$.

Units and functional. Use Hartree atomic units $\hbar=m_e=e=1$ and $q\ge1$ spin states, $\gamma_q=\frac3{10}(6\pi^2/q)^{2/3}$, and a von Weizsäcker constant $A > 0$ (the exact kinetic energy of one orbital with kinetic energy $-\frac12\Delta$ corresponds to $A=\frac12$). For charges $Z_k > 0$ at distinct $R_k$, $Z=\sum_kZ_k$, and with $V$, $D$, $U$ as in Teller's no-binding theorem, define for $\rho\ge0$ with $\sqrt\rho\in H^1(\mathbb R^3)$

$$\mathcal E^{\mathrm{TFW}}(\rho)=A\int|\nabla\sqrt\rho|^2+\gamma_q\int\rho^{5/3}-\int V\rho+D(\rho,\rho)+U,$$

and $E^{\mathrm{TFW}}(\lambda)=\inf\{\mathcal E^{\mathrm{TFW}}(\rho):\int\rho=\lambda\}$ for $\lambda\ge0$.

Theorem. There is $\lambda_c=\lambda_c(A,q,Z_k,R_k)$ with $Z < \lambda_c < \infty$ such that:

1. for $0 < \lambda\le\lambda_c$, $E^{\mathrm{TFW}}(\lambda)$ has a minimizer, it is unique, and it is strictly positive, with $\sqrt\rho$ continuous and solving $-A\Delta\sqrt\rho+(\frac53\gamma_q\rho^{2/3}-V+|\cdot|^{-1}*\rho+\mu)\sqrt\rho=0$ for some $\mu\ge0$;
2. for $\lambda > \lambda_c$ there is no minimizer, and $E^{\mathrm{TFW}}(\lambda)=E^{\mathrm{TFW}}(\lambda_c)$;
3. $\lambda\mapsto E^{\mathrm{TFW}}(\lambda)$ is convex and nonincreasing on $[0,\infty)$, strictly decreasing on $[0,\lambda_c]$.

## Context

Graduate/research. The gradient correction repairs the unphysical features of Thomas–Fermi theory (infinite density at the nuclei, no negative ions) while keeping a convex variational problem in the density.

## Depends on

- [Teller's no-binding theorem in Thomas–Fermi theory](teller-no-binding-theorem-in-thomas-fermi-theory.md)

## Proof depends on

None.

## Expansion

Convexity: $\rho\mapsto\int|\nabla\sqrt\rho|^2$ is convex, $\int\rho^{5/3}$ is strictly convex and $D$ is positive definite, so $\mathcal E^{\mathrm{TFW}}$ is strictly convex, giving uniqueness and convexity of $E^{\mathrm{TFW}}$. Existence for the relaxed problem $\int\rho\le\lambda$ follows from coercivity and weak lower semicontinuity in $\sqrt\rho\in H^1$; the Euler–Lagrange equation and a Harnack argument give strict positivity. The Euler–Lagrange multiplier satisfies $\mu\ge0$, with $\mu > 0$ for $\lambda < \lambda_c$ and $\mu=0$ at $\lambda=\lambda_c$; $\lambda_c$ is the largest $\lambda$ for which the constraint $\int\rho=\lambda$ is attained. To show $\lambda_c > Z$, test with a small amount of extra charge far away: the kinetic cost decays faster than the residual attraction from the polarized neutral system. Finiteness of $\lambda_c$ follows from a Benguria–Lieb-type multiplication of the Euler–Lagrange equation by a weight. Missing prerequisites: the von Weizsäcker functional on $\{\rho:\sqrt\rho\in H^1\}$ and its convexity, and the Euler–Lagrange theory for constrained convex functionals.

## Sources

- Rafael Benguria, Haim Brezis and Elliott H. Lieb, *The Thomas-Fermi-von Weizsäcker theory of atoms and molecules*, Communications in Mathematical Physics 79 (1981), no. 2, 167–180. <https://doi.org/10.1007/bf01942059>
