# Proton electrochemical potential difference across a membrane

Consider two solutions separated by a membrane, at the same absolute temperature $T>0$ in K and with the same standard chemical potential for $\mathrm H^+$. On each side $s\in\{\mathrm{in},\mathrm{out}\}$, let $\phi_s$ be the electric potential in V and $a_s>0$ the dimensionless proton activity. Set $\mathrm{pH}_s=-\log_{10}a_s$. Let $R>0$ be the molar gas constant in J/(mol·K) and $F>0$ the Faraday constant in C/mol.

For transfer from outside to inside, take differences as inside minus outside. For a proton (charge number $+1$), define the **molar electrochemical potential difference** in J/mol by

$$
\Delta\widetilde\mu_{\mathrm H^+}
:= F(\phi_{\mathrm{in}}-\phi_{\mathrm{out}})
-RT\ln(10)\,(\mathrm{pH}_{\mathrm{in}}-\mathrm{pH}_{\mathrm{out}}).
$$

The electrical contribution is the first term and the pH contribution is the second, including its minus sign.

See also [Nernst equation for a cell reaction](../../../Chemistry/chemical-thermodynamics/galvanic-cells-and-the-nernst-equation/nernst-equation-for-a-cell-reaction.md) and [Membrane equilibria and permeation](../../biochemistry/molecular-foundations/membrane-equilibria-and-permeation/README.md).

## Depends on

- [Molar electrochemical potential of an ion species](electrochemical-potential.md)
- [Chemical potential in terms of relative activity](../../../Chemistry/chemical-thermodynamics/reaction-gibbs-energy-and-equilibrium-constants/chemical-potential-in-terms-of-relative-activity.md)
- [Change of base with a total real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithms-to-an-arbitrary-base/change-of-base-with-a-total-real-logarithm.md)

## Proof depends on

None.

## Sources

- The definition here specialises the ATLAS two-phase balance [Electrochemical Potential sub](../../../Chemistry/chemical-thermodynamics/reaction-gibbs-energy-and-equilibrium-constants/electrochemical-potential-sub.md) to protons in pH notation. See also [Real logarithm of a quotient](../../../Physics/quantities-and-measurement/quantity-calculus-and-dimensionless-groups/log-ratio-eq-log-sub-log.md).
