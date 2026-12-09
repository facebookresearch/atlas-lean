# Angular Taylor expansion of the logarithm

Let $G$ be holomorphic in its convergence disc at $0$, let $r>0$ be inside that disc, and suppose $G$ takes positive real values on a real neighbourhood of $r$. Take the holomorphic logarithm of $G$ near $r$ with value $\log G(r)$ at $r$. Write $a(r)$ and $b(r)$ for the Hayman auxiliary functions of $G$. For fixed $r$, the expansion at angle zero is

$$\log G(re^{i\theta})=\log G(r)+i\theta a(r)-\tfrac12\theta^2 b(r)+O(\theta^3).$$

## Depends on

- [Hayman auxiliary function $A$](../../../../../Analysis/complex-analysis/entire-functions/hayman-admissibility/hayman-auxiliary-a.md)
- [Hayman auxiliary function $B$](../../../../../Analysis/complex-analysis/entire-functions/hayman-admissibility/hayman-auxiliary-b.md)

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.5.1, Eqs. (46)–(48), p. 564](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [errata for p. 555, Eq. (25)](https://ac.cs.princeton.edu/errata), flags the order of the remainder in the separate coefficient-phase expansion. The fixed-radius remainder here follows the angle series (46).
