# From Laplace pressure to Ostwald ripening

A small drop can lose material to a larger one without touching it. In the quasistatic model, a smaller radius means a larger pressure jump and a higher interfacial chemical potential.

Consider a spherical drop in three dimensions with differentiable radius $R=R(t)>0$. The interior is rich in the component with positive composition. Write $\pm m$ for the planar coexistence values, $m>0$, $\gamma>0$ for the tension, $M>0$ for the mobility and $\alpha>0$ for the second derivative of the bulk energy density at either minimum. All four parameters are constant.

Use the following reduced model at each instant:

- Let $\Delta p$ and $\Delta\Pi$ denote the mechanical and osmotic pressure jumps, respectively, measured from outside to inside. Balance on a hemisphere gives the Laplace pressure $\Delta p=2\gamma/R$. Take $\Delta\Pi=\Delta p$.
- Let $\mu_I$ be the interface chemical potential relative to planar coexistence. Use linearised local equilibrium: to first order $\Delta\Pi=2m\mu_I$, and the inside and outside composition traces are $m+\mu_I/\alpha$ and $-m+\mu_I/\alpha$, respectively. The reduced model uses these relations as equalities.
- Outside the drop the composition is $-m+v(r)$ at radial distance $r$. The function $v$ is $C^1$ up to $R$ from the right and $C^2$ for $r>R$. The field $x\mapsto v(|x|)$ is harmonic there, $v(R)=\mu_I/\alpha$ and $v(r)\to\epsilon$ as $r\to\infty$, for ambient excess $\epsilon\in\mathbb R$.
- The signed outward current is $J(r)=-M\alpha v'(r)$. Assume zero interior current and impose the interfacial balance $2m\dot R=-J(R)$, with composition jump $2m$ from the two traces above.

**Theorem.** The instantaneous radius law is

$$
\dot R=\frac{M\alpha}{2mR}\left(\epsilon-\frac{\gamma}{\alpha mR}\right).
$$

For $\epsilon>0$ the critical radius is $R_\epsilon=\gamma/(\alpha m\epsilon)$. At the same ambient excess, drops below $R_\epsilon$ shrink and those above it grow; at equality the instantaneous velocity vanishes.

## Remarks

The source's claims beyond the statement above. In the accepted manuscript Cates and Tjhung use local equilibrium at weak curvature and a linear bulk response near coexistence (§5.2, pp. 10–11). They describe molecular transfer through the surrounding liquid from smaller drops to larger ones. Taking a typical radius comparable to $R_\epsilon$ gives their estimate $(M\gamma t/m^2)^{1/3}$ for that radius at time $t>0$ (§5.4, p. 13, (5.10)–(5.12)).

## Depends on

- [Harmonicity on an open set](../../../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Radial dependence](../../../../../../function-spaces/radial-sobolev-embedding/is-radial.md)

## Proof depends on

- [Laplacian of a radial field](../../../../../../potential-theory/fundamental-solutions-of-the-laplacian/laplacian-in-terms-of-the-radial-profile.md)
- [Real mean value theorem](../../../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Related topics

- [Mullins–Sekerka interface conditions in the sharp-interface limit](../cahn-hilliard-sharp-interface-mullins-sekerka-limit.md)

## Sources

- Cates, M. E.; Tjhung, E. [*Theories of binary fluid mixtures: from phase-separation kinetics to active emulsions*](https://api.repository.cam.ac.uk/server/api/core/bitstreams/2bf20467-f370-4056-9002-f60e83b75935/content), J. Fluid Mech. 836 (2018), P1. Read as the accepted manuscript, University of Cambridge repository, doi:10.17863/CAM.17827. See §3.3, p. 7, after (3.10) for osmotic pressure; §5.2, pp. 10–11, (5.5), the trace shifts after (5.6), the radial exterior problem and (5.7) for the reduced model; §5.4, p. 13, figure 2(a) and (5.10)–(5.12) for the growth threshold and size estimate. Here $m$ denotes the positive binodal composition. The sign convention for $J$ uses the radial flux formula before (5.7) and the velocity in (5.7), not the intervening surface evaluation.
