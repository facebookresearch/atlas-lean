# Spinodal growth and the fastest composition mode

How does flow affect the wavelength selected when a uniform liquid first starts to demix?

Consider deterministic [Model H](model-h.md) on $\mathbb R^d$, $d\ge 1$, or its no-flow counterpart, deterministic Model B. Take constant mobility $M>0$, gradient coefficient $\kappa>0$ and bulk density $f(s)=as^2/2+bs^4/4$ with $a\in\mathbb R$, $b>0$. In Model H both viscosity and density are constant and positive. Linearise about a mixture at rest with constant pressure and uniform composition $c\in\mathbb R$. Put $A=f''(c)=a+3bc^2$.

**Theorem.** For either model the composition perturbation $h$ obeys the same linear equation, independent of the velocity perturbation:

$$
\partial_t h=M\Delta(Ah-\kappa\Delta h).
$$

Here linearisation means taking the coefficient of first order in a smooth perturbation of the fields. For every wave vector $k\in\mathbb R^d$, write $q=|k|$. A composition mode $h(x,t)=H(t)\exp(i k\cdot x)$, with differentiable complex amplitude $H$ and $i^2=-1$, has

$$
H'(t)=\lambda(q)H(t),\qquad
\lambda(q)=-Mq^2(A+\kappa q^2).
$$

Inside the spinodal, meaning $A<0$, the growth rate is positive precisely for $0<q<\sqrt{-A/\kappa}$. Its maximum over $q\ge 0$ occurs at the unique magnitude

$$
q_* = \sqrt{\frac{-A}{2\kappa}}.
$$

## Depends on

- [The coupled and no-flow models](model-h.md)
- [Cahn–Hilliard diffusion](../ginzburg-landau-free-energy-and-phase-field-flows.md)

## Proof depends on

- [A pressure shift decouples the linearised equations of Model H at rest](pressure-shift-in-the-linearised-model.md)
- [Differentiation of the complex exponential](../../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)

## Expansion

Check the wave-number convention against the source. Separate the plane-wave substitution in the linear composition equation from the maximisation over $q\ge 0$, keeping the magnitude distinct from its square.

## Sources

- Cates, M. E.; Tjhung, E. [*Theories of binary fluid mixtures: from phase-separation kinetics to active emulsions*](https://api.repository.cam.ac.uk/server/api/core/bitstreams/2bf20467-f370-4056-9002-f60e83b75935/content), J. Fluid Mech. 836 (2018), P1. Read as the accepted manuscript, University of Cambridge repository, doi:10.17863/CAM.17827. See §3.1, p. 5, (3.3) for the polynomial and §4, pp. 8–9, (4.3)–(4.6) and (4.9)–(4.10) for the models. Section 5.1, pp. 9–10, (5.1)–(5.4) and the paragraph following (5.4) specify the linearisation and wave-number convention. The result including the maximiser is derived here. The expression printed for $q_*$ on p. 10 of this manuscript gives $q_*^2$ instead.
