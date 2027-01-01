# Benguria–Brezis–Lieb existence, uniqueness and negative-ion theorem for Thomas–Fermi–von Weizsäcker theory

Adding the von Weizsäcker gradient term to Thomas–Fermi theory gives a strictly convex density functional with a unique minimizer for every electron number up to a critical value $\lambda_c$, which exceeds the total nuclear charge, so some excess negative charge can be bound, though not necessarily a whole electron; no minimizer exists above $\lambda_c$.

Units and functional. Use Hartree atomic units $\hbar=m_e=e=1$, $q\ge1$ spin states, the Thomas–Fermi constant $\gamma_q$ of the linked Thomas–Fermi functional page, and a von Weizsäcker constant $A > 0$ (for one real nonnegative orbital, or one with constant phase and fixed spin, the exact kinetic energy with $-\frac12\Delta$ is the gradient term with $A=\frac12$). For charges $Z_k > 0$ at distinct $R_k$, $Z=\sum_kZ_k$, and with $V$, $D$, $U$ as on the Thomas–Fermi functional page, define for $\rho\ge0$ with $\sqrt\rho\in H^1(\mathbb R^3)$

$$\mathcal E^{\mathrm{TFW}}(\rho)=A\int|\nabla\sqrt\rho|^2+\gamma_q\int\rho^{5/3}-\int V\rho+D(\rho,\rho)+U,$$

and $E^{\mathrm{TFW}}(\lambda)=\inf\{\mathcal E^{\mathrm{TFW}}(\rho):\int\rho=\lambda\}$ for $\lambda\ge0$.

Theorem. There is $\lambda_c=\lambda_c(A,q,Z_k,R_k)$ with $Z < \lambda_c < \infty$ such that:

1. for $0 < \lambda\le\lambda_c$, $E^{\mathrm{TFW}}(\lambda)$ has a minimizer, it is unique, and it is strictly positive, with $\sqrt\rho$ continuous and solving $-A\Delta\sqrt\rho+(\frac53\gamma_q\rho^{2/3}-V+|\cdot|^{-1}*\rho+\mu)\sqrt\rho=0$ for some $\mu\ge0$;
2. for $\lambda > \lambda_c$ there is no minimizer, and $E^{\mathrm{TFW}}(\lambda)=E^{\mathrm{TFW}}(\lambda_c)$;
3. $\lambda\mapsto E^{\mathrm{TFW}}(\lambda)$ is convex and nonincreasing on $[0,\infty)$, strictly decreasing on $[0,\lambda_c]$.

## Context

Graduate/research. The gradient correction repairs the unphysical features of Thomas–Fermi theory (infinite density at the nuclei, no negative ions) while keeping a convex variational problem in the density. The abstract of Benguria, Brezis and Lieb states the existence and uniqueness of solutions of the Thomas–Fermi–von Weizsäcker equation and that they minimize the energy functional. The finiteness $\lambda_c < \infty$ is due to Benguria and Lieb, whose abstract states that the maximal number of electrons that can be bound in this theory exceeds the nuclear charge of an atom by at most one and the total nuclear charge of a molecule by at most the number of its atoms, so that $\lambda_c\le Z+K$ for $K$ nuclei. These numerical bounds are for the values of the constants fixed in their paper, and are not claimed here for arbitrary $A$ and $q$; Solovej describes this as the solution of the ionization conjecture in the Thomas–Fermi–von Weizsäcker model (p. 511).

## Depends on

- [Thomas–Fermi functional and energy](thomas-fermi-functional-and-energy.md)

## Proof depends on

None.

## Expansion

Convexity: $\rho\mapsto\int|\nabla\sqrt\rho|^2$ is convex, $\int\rho^{5/3}$ is strictly convex and $D$ is positive definite, so $\mathcal E^{\mathrm{TFW}}$ is strictly convex, giving uniqueness and convexity of $E^{\mathrm{TFW}}$. Existence for the relaxed problem $\int\rho\le\lambda$ follows from coercivity and weak lower semicontinuity in $\sqrt\rho\in H^1$; the Euler–Lagrange equation and a Harnack argument give strict positivity. The Euler–Lagrange multiplier satisfies $\mu\ge0$, with $\mu > 0$ for $\lambda < \lambda_c$ and $\mu=0$ at $\lambda=\lambda_c$; $\lambda_c$ is the largest $\lambda$ for which the constraint $\int\rho=\lambda$ is attained. To show $\lambda_c > Z$, suppose $\lambda_c\le Z$ and take the minimizer $\rho$ at $\lambda_c$, where $\mu=0$. Then $\sqrt\rho$ is a positive square-integrable solution of $-A\Delta\sqrt\rho+W\sqrt\rho=0$ with $W=\frac53\gamma_q\rho^{2/3}-V+|\cdot|^{-1}*\rho$. Here $\rho^{2/3}\in L^{3/2}$, and by Newton's theorem the spherical averages of $-V+|\cdot|^{-1}*\rho$ are at most $(\lambda_c-Z)/|x|\le0$ outside a ball containing the nuclei. A positive solution of such an equation is not square integrable, a contradiction. Finiteness of $\lambda_c$ follows from a Benguria–Lieb-type multiplication of the Euler–Lagrange equation by a weight. Missing prerequisites: the von Weizsäcker functional on $\{\rho:\sqrt\rho\in H^1\}$ and its convexity, the Euler–Lagrange theory for constrained convex functionals, and the lemma that these positive solutions are not square integrable.

## Sources

- Rafael Benguria, Haim Brezis and Elliott H. Lieb, *The Thomas-Fermi-von Weizsäcker theory of atoms and molecules*, Communications in Mathematical Physics 79 (1981), no. 2, 167–180; abstract. <https://doi.org/10.1007/bf01942059>
- R. Benguria and E. H. Lieb, *The most negative ion in the Thomas-Fermi-von Weizsacker theory of atoms and molecules*, Journal of Physics B: Atomic and Molecular Physics 18 (1985), no. 6, 1045–1059; abstract. <https://doi.org/10.1088/0022-3700/18/6/006>
- Jan Philip Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158 (2003), no. 2, 509–576, §1, p. 511 and reference [3]; numbers from arXiv:math-ph/0012026v3. <https://doi.org/10.4007/annals.2003.158.509>
