# Thermal contacts from one total cooling curve

A homogeneous rod of known length $L>0$ and unit volumetric heat capacity has unknown diffusivity $\kappa>0$ and two unknown finite conductances $a,b\ge0$ to surroundings held at temperature zero. The model, including the sign and units of the conductances, is

$$u_t=\kappa u_{xx},\qquad \kappa u_x(0,t)=a u(0,t),\qquad -\kappa u_x(L,t)=b u(L,t).$$

Start with $u(\cdot,0)=1$ in $L^2(0,L)$ and use the heat semigroup with these separated boundary conditions. Compatibility at the initial corners is not required. Observe **only** the total heat $H(t)=\int_0^L u(x,t)\,dx$ for $t>0$, in known time units. Reversing the rod always preserves this record.

If both conductances are positive and unequal, the curve determines $\kappa$ and the unordered pair $\{a,b\}$ uniquely. The complete exceptions are as follows:

- If $H\equiv L$, both ends are insulated and every positive diffusivity works.
- The triple $(\kappa,\{h,0\})$ with $h>0$ and the triple $(\kappa/4,\{h/2,h/2\})$ have identical curves. These two triples, up to swapping ends, form the entire fiber of either record.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md): the spatial operator $-\kappa\partial_x^2$ with the two Robin conditions above, a Neumann condition at an end of zero conductance.

## Proof depends on

- [Spectral theorem for regular Sturm–Liouville problems](eigenfunction-basis.md): the eigenfunction expansion of that operator, which defines the heat semigroup and expands the total heat.

## Expansion

- The heat semigroup of the Robin operator on $L^2(0,L)$, defined through the eigenfunction expansion.
- The Laplace transform of a sum of exponentials $e^{-\lambda t}$, $\lambda\ge0$, with nonnegative weights, by termwise integration.
- Green's identity for two functions satisfying the same Robin condition, to compute resolvent coefficients.
- Uniqueness of the coefficients of an asymptotic expansion in powers of $s^{-1/2}$ as $s\to\infty$.
- Invertibility of a Vandermonde matrix at distinct nodes, so that the first four moments determine a measure with at most four atoms.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1, (6.1.1), (6.1.3)–(6.1.5), printed p. 209, for the interval heat equation, initial data and separated time factor; §6.1.3(b),(e) and §6.1.4, printed p. 212, for the Neumann and Robin alternatives and the constant Neumann mode.

The main result is derived here.
