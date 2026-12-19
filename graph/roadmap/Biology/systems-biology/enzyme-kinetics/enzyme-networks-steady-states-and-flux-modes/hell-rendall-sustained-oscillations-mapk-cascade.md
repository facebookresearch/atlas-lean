# Hell-Rendall theorem: the Huang-Ferrell MAP kinase cascade with mass action admits sustained oscillations

The mass-action Huang-Ferrell model of the three-layer MAP kinase cascade, without explicit feedback, has periodic solutions for suitable parameters, proved by geometric singular perturbation theory and a Hopf bifurcation.

Let the Huang-Ferrell MAPK cascade be the mass-action network in which MAPKKK is activated by a single phosphorylation and MAPKK and MAPK each undergo dual sequential distributive phosphorylation by the active upstream kinase and dephosphorylation by phosphatases, with all enzyme-substrate intermediates, positive rate constants and positive total amounts.

**Theorem (Hell and Rendall, 2016).** Under the hypotheses above, there exist positive rate constants and total amounts for which the cascade has a nonconstant periodic solution:

$$
\exists\,\kappa,T:\quad x(t+P)=x(t)\ \text{for some}\ P>0\ \text{and a nonconstant solution}\ x .
$$

The proof passes to a limit of fast enzyme kinetics in which the dynamics reduce by Fenichel theory to a lower-dimensional Michaelis-Menten-type system, shows that this system undergoes a Hopf bifurcation producing a hyperbolic periodic orbit, and continues the orbit back to the full system.

## Depends on

None.

## Proof depends on

- [Statement of the local Hopf bifurcation theorem on ℝᴺ](../../../../Biology/systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)
- [Fenichel slow manifold for Michaelis–Menten kinetics](../../../../Biology/systems-biology/enzyme-kinetics/total-and-reverse-qssa/fenichel-slow-manifold-for-michaelis-menten-kinetics.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The Huang-Ferrell cascade and its mass-action equations with conservation laws.
2. Geometric singular perturbation reduction to a Michaelis-Menten-type limit system.
3. Hopf bifurcation in the reduced system and hyperbolicity of the resulting periodic orbit.
4. Persistence of the orbit for small perturbation parameter and conclusion for the full system.

## Sources

- [J. Hell and A. D. Rendall, *Sustained oscillations in the MAP kinase cascade*, Mathematical Biosciences 282 (2016), 162-173.](https://doi.org/10.1016/j.mbs.2016.10.011)
