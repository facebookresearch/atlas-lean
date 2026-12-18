# Brinkman–Rice Metal–Insulator Transition in the Gutzwiller Approximation

In the Gutzwiller approximation for the half-filled paramagnetic Hubbard model, the optimal double occupancy and quasiparticle weight vanish continuously at the critical interaction $U_c=8|\bar\varepsilon|$, where the effective mass diverges.

Let $\bar\varepsilon<0$ be the noninteracting kinetic energy per site (both spins summed) of the half-filled band, and $U\ge0$ the on-site repulsion. At half filling with $n_\uparrow=n_\downarrow=\tfrac12$, the Gutzwiller approximation assigns to a Gutzwiller wavefunction with double occupancy $d\in[0,\tfrac14]$ the energy per site

$$
E(d)=q(d)\,\bar\varepsilon+U d,\qquad q(d)=8d(1-2d),
$$

where $q(d)$ is the kinetic-energy reduction (quasiparticle weight) factor. Put $U_c=8|\bar\varepsilon|$ and $u=U/U_c$.

**Theorem.** $E$ is strictly convex on $[0,\tfrac14]$. If $0\le U<U_c$, its unique minimizer and the corresponding values are

$$
d^{*}=\frac{1-u}{4},\qquad q(d^{*})=1-u^{2},\qquad E(d^{*})=-|\bar\varepsilon|\,(1-u)^{2} .
$$

If $U\ge U_c$, the unique minimizer is $d^{*}=0$, with $q=0$ and $E=0$. Consequently $d^{*}$ and $q$ tend to $0$ continuously as $U\to U_c^{-}$, and the effective-mass ratio $m^{*}/m=1/q=(1-u^{2})^{-1}$ diverges there.

## Context

Brinkman and Rice obtained the first description of a correlation-driven (Mott) metal–insulator transition as a vanishing quasiparticle weight; the picture of a diverging effective mass is a standard reference for heavy, nearly localized electrons in transition-metal oxides.

## Depends on

None.

## Proof depends on

None.

## Expansion

With $|\bar\varepsilon|=U_c/8$, one has $E(d)=16|\bar\varepsilon|d^{2}-8|\bar\varepsilon|d+Ud$, a quadratic with positive leading coefficient, hence strictly convex. Its stationary point is $d=(1-u)/4$, which lies in $[0,\tfrac14]$ exactly when $0\le u\le1$; otherwise the minimum over the interval is at the endpoint $d=0$. Substitution gives $q=2(1-u)\cdot\tfrac{1+u}{2}=1-u^{2}$ and the energy formula. The analytic part is elementary; the remaining prerequisite is the derivation of the Gutzwiller-approximation factor $q(d)$ from the general formula $q=\big[\sqrt{(n_\sigma-d)(1-n_\sigma-n_{-\sigma}+d)}+\sqrt{(n_{-\sigma}-d)d}\big]^{2}/\big(n_\sigma(1-n_\sigma)\big)$ by combinatorial counting of configurations, together with its specialization to half filling.

## Sources

- W. F. Brinkman, T. M. Rice, Application of Gutzwiller's variational method to the metal-insulator transition, Phys. Rev. B 2 (1970) 4302–4304. [doi:10.1103/PhysRevB.2.4302](https://doi.org/10.1103/PhysRevB.2.4302)
