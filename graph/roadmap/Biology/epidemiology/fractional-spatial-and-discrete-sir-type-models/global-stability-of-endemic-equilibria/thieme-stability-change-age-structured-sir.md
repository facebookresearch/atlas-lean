# Thieme's stability change of the endemic equilibrium in age-structured SIR models

Unlike unstructured SIR models, age-structured SIR models with age-dependent transmission can have an unstable endemic equilibrium: there are separable transmission kernels with $R_0>1$ for which the endemic equilibrium loses stability and sustained oscillations arise through a Hopf bifurcation.

Let an age-structured SIR model in a stable population on ages $[0,a_\dagger)$ have recovery rate $\gamma>0$ and separable transmission kernel $\beta(a,s)=b_1(a)b_2(s)$ with $b_1,b_2$ nonnegative, bounded and not identically zero, and let $R_0>1$, so a unique endemic equilibrium exists. Its linear stability is determined by the roots $z\in\mathbb{C}$ of a characteristic equation $\Delta(z)=0$, with $\Delta$ analytic in a right half-plane.

**Theorem (Thieme, 1991).** Under the hypotheses above, there exist age profiles $b_1,b_2$ and parameters with $R_0>1$ for which the characteristic equation has a root

$$
\Delta(z)=0\quad\text{with}\quad\operatorname{Re}z>0 ,
$$

so the endemic equilibrium is unstable, and along a one-parameter family a pair of complex roots crosses the imaginary axis transversally, giving a Hopf bifurcation to periodic solutions; age structure alone can therefore produce recurrent epidemics.

## Depends on

None.

## Proof depends on

- [Supercritical and subcritical planar Hopf bifurcation](../../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/supercritical-and-subcritical-hopf-bifurcation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Age-structured SIR model with separable kernel and its unique endemic equilibrium.
2. Linearization and the characteristic equation $\Delta(z)=0$.
3. Choice of age profiles producing roots in the right half-plane and the Hopf bifurcation.

## Sources

- [H. R. Thieme, *Stability Change of the Endemic Equilibrium in Age-Structured Models for the Spread of S—I—R Type Infectious Diseases*, in S. Busenberg and M. Martelli (eds.), Differential Equations Models in Biology, Epidemiology and Ecology, Lecture Notes in Biomathematics 92, Springer (1991), 139-158](https://doi.org/10.1007/978-3-642-45692-3_10)
