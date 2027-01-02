# Liquid contents satisfying both hydraulic bounds

For one layer let $0<\phi\le 1$ be the porosity, $0\le\eta\le\phi$ the ice volume fraction,
$B>0$ the soil exponent and $\psi_s<0$ the saturation potential in mm. Set $M=10^8$ in mm
and define the dimensionless fraction

$$
\theta_{\min}=\phi\max\left\{0.01,\left(\frac{-\psi_s}{M}\right)^{1/B}\right\}.
$$

For a stored liquid volume fraction $0\le\theta\le\phi-\eta$, consider the two requirements

$$
\theta/\phi\ge0.01,\qquad \psi_s(\theta/\phi)^{-B}\ge -M,
$$

where the second expression is evaluated only for positive $\theta$ and zero fails the first
requirement. Both requirements hold if and only if $\theta\ge\theta_{\min}$. Thus a stored
fraction meeting the two bounds exists if and only if $\theta_{\min}\le\phi-\eta$.
Equality gives exactly one admissible fraction. This criterion is not a rule for changing
the stored water depth.

## Depends on

- [Linearized CLM5 soil water flux on admissible inputs](clm5-linearized-soil-water-flux.md), for the layer variables and hydraulic bounds.

## Proof depends on

- Strict monotonicity of raising a positive real number to a positive real power.

## Expansion

Check each equality case and the empty admissible interval when ice leaves too little
pore volume. Distinguish a volume fraction from a depth measured in millimetres.

## Sources

The combined lower bound is derived here from the two conditions in the linked flux page.
For those conditions see D. Lawrence et al., *Technical Description of version 5.0 of the
Community Land Model (CLM)*, NCAR, documentation dated 23 March 2020, §7.3.1, (7.53).
