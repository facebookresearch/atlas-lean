# Lippmann Electrocapillary Equation and Potential of Zero Charge

For an ideally polarizable electrode at fixed temperature, pressure and electrolyte composition, the slope of the interfacial tension with respect to potential equals minus the electrode charge density, so the electrocapillary curve is concave where the capacitance is positive and peaks exactly at the potential of zero charge.

Let $I\subset\mathbb{R}$ be an open interval of electrode potentials $E$ (measured against a fixed reference electrode) on which the interface is ideally polarizable. Assume the Gibbs adsorption (electrocapillary) relation

$$
-d\gamma=\sigma\,dE+\sum_{i}\Gamma_i\,d\mu_i\qquad\text{at fixed }T,\ p,
$$

where $\gamma$ is the interfacial tension, $\sigma$ the charge density on the metal side, and $\Gamma_i$, $\mu_i$ the relative surface excesses and chemical potentials of the independent neutral electrolyte components. Hold $T$, $p$ and all $\mu_i$ fixed, and assume $\gamma\in C^2(I)$. Then:

1. (Lippmann.) For all $E\in I$,

    $$
    \left(\frac{\partial\gamma}{\partial E}\right)_{T,p,\mu}=-\sigma(E),\qquad \left(\frac{\partial^2\gamma}{\partial E^2}\right)_{T,p,\mu}=-C_d(E),
    $$

    where $C_d=(\partial\sigma/\partial E)_{T,p,\mu}$ is the differential capacitance.

2. If $C_d(E)>0$ for all $E\in I$ and there is $E_{pzc}\in I$ with $\sigma(E_{pzc})=0$, then $E_{pzc}$ is unique, $\gamma$ is strictly concave on $I$, and $E_{pzc}$ is the unique global maximizer of $\gamma$ on $I$.

## Context

The Lippmann equation is the thermodynamic foundation of electrocapillarity: it converts measured interfacial tension curves (for example at a mercury electrode) into charge and capacitance data, and identifies the electrocapillary maximum with the potential of zero charge.

## Depends on

None.

## Proof depends on

None.

## Expansion

With $d\mu_i=0$, the electrocapillary relation reduces to $d\gamma=-\sigma\,dE$, so $\partial\gamma/\partial E=-\sigma$; differentiating once more gives $\partial^2\gamma/\partial E^2=-C_d$. If $C_d>0$ on $I$, then $\sigma$ is strictly increasing, so it has at most one zero, and $\gamma'=-\sigma$ is positive for $E<E_{pzc}$ and negative for $E>E_{pzc}$; hence $E_{pzc}$ is the unique global maximizer and $\gamma''<0$ gives strict concavity. The foundational prerequisite is the derivation of the electrocapillary relation from the Gibbs–Duhem equation for the interfacial region with the electrode charge as a thermodynamic variable (including the choice of reference electrode reversible to one ion), which is taken as the hypothesis here; the remaining steps are one-variable calculus.

## Sources

- [G. Lippmann, Beziehungen zwischen den capillaren und elektrischen Erscheinungen, Ann. Phys. 225 (1873) 546–561](https://doi.org/10.1002/andp.18732250807)
- [D. C. Grahame, The electrical double layer and the theory of electrocapillarity, Chem. Rev. 41 (1947) 441–501](https://doi.org/10.1021/cr60130a002)
