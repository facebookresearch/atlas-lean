# Ussing flux-ratio theorem for passive ion transport

If ions cross a membrane passively and independently, the ratio of unidirectional influx to efflux equals $(c_o/c_i)e^{-zFV/(RT)}$; a deviation shows that the independence assumption fails, through coupling such as single-file movement or through active transport.

Let an ion of valence $z\ne0$ cross a membrane by passive electrodiffusion at steady state between outside and inside concentrations $c_o,c_i>0$, with membrane potential $V=\psi_i-\psi_o$, each ion moving independently of all others, and let $J_{\mathrm{in}},J_{\mathrm{out}}>0$ be the unidirectional tracer fluxes.

**Theorem (Ussing, 1949).** Under the hypotheses above, for any fixed potential and diffusion-coefficient profiles within the membrane,

$$
\frac{J_{\mathrm{in}}}{J_{\mathrm{out}}}=\frac{c_o}{c_i}\exp\Bigl(-\frac{zFV}{RT}\Bigr).
$$

Hence a measured ratio different from the right-hand side shows that the independence assumption fails. Hodgkin and Keynes modelled single-file channels by the $n'$-th power of the right-hand side with $n'>1$; distinguishing such coupling from active transport requires comparing explicit models.

## Depends on

None.

## Proof depends on

- [One-dimensional Nernst–Planck flux](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/nernst-planck-flux.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Independence principle and unidirectional tracer fluxes across a membrane
2. Integration of the Nernst-Planck equation for each tracer separately at steady state
3. Flux-ratio equation and its use, with the single-file exponent as a model-dependent generalization

## Sources

- [H. H. Ussing, *The distinction by means of tracers between active transport and diffusion*, Acta Physiol. Scand. 19 (1949), 43-56](https://doi.org/10.1111/j.1748-1716.1949.tb00633.x)
- [A. L. Hodgkin and R. D. Keynes, *The potassium permeability of a giant nerve fibre*, J. Physiol. 128 (1955), 61-88](https://doi.org/10.1113/jphysiol.1955.sp005291)
