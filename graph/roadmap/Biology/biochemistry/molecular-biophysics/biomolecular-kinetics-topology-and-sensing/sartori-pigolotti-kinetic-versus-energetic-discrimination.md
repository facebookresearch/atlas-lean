# Sartori-Pigolotti theorem: copying accuracy is governed by kinetic or energetic discrimination regimes with distinct speed-dissipation trade-offs

In stochastic models of template copying, accuracy is governed either by energetic discrimination, best near equilibrium, or by kinetic discrimination, best far from equilibrium, according to which of the binding-energy and barrier differences is larger.

Let a copolymer grow on a template by stochastic addition and removal of correct and incorrect monomers at the tip, with incorrect monomers having binding free energy higher by $\delta>0$ and kinetic barrier higher by $\delta^{\ddagger}$ (in units of $k_BT$), and with the growth driven by a chemical potential difference that sets the velocity $v\ge0$. In the stationary state let $\eta(v)$ be the error fraction and $\sigma(v)$ the entropy production per monomer.

**Theorem (Sartori and Pigolotti, 2013).** Under the hypotheses above, near equilibrium the error tends to the energetic value $e^{-\delta}/(1+e^{-\delta})$, while at maximal driving it tends to the kinetic value $e^{-\delta^{\ddagger}}/(1+e^{-\delta^{\ddagger}})$; if $\delta>\delta^{\ddagger}$ (energetic discrimination) the error increases with speed and dissipation, and if $\delta^{\ddagger}>\delta$ (kinetic discrimination) it decreases:

$$
\lim_{v\to0}\eta(v)=\frac{e^{-\delta}}{1+e^{-\delta}},\qquad \lim_{v\to v_{\max}}\eta(v)=\frac{e^{-\delta^{\ddagger}}}{1+e^{-\delta^{\ddagger}}}.
$$

The two regimes have opposite speed-accuracy and dissipation-accuracy trade-offs; exact formulas for $\eta$, $v$ and $\sigma$ follow from the stationary law of the Markov chain describing the tip, as derived in the source.

## Depends on

None.

## Proof depends on

- [Markov chain tree theorem](../../../../Biology/systems-biology/stochastic-mass-action-metabolic-control-and-flu/tree-weight-vec-mul-eq-zero.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Copolymerization model with template-dependent rates and driving.
2. Exact stationary error and velocity from a Markov chain on the tip.
3. Entropy production of copying.
4. Classification into energetic and kinetic regimes and their limits.

## Sources

- [P. Sartori and S. Pigolotti, *Kinetic versus energetic discrimination in biological copying*, Physical Review Letters 110 (2013), 188101.](https://doi.org/10.1103/PhysRevLett.110.188101)
