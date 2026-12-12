# Free Energy

The variational free energy
$F(q, y) = \int \ln(q(u) / p(y, u)) \, (q \cdot \mu)(du)$, the integral of the log ratio against
the recognition law $q \cdot \mu$, taken in $[-\infty, +\infty]$ as the integral of its positive
part minus the integral of its negative part, each in $[0, \infty]$, with
$\infty - \infty = -\infty$, as in `EReal`. It is defined independently of KL divergence.

## Sources

- Kiebel, Daunizeau and Friston (2008), Methods, "Variational Inversion", Equation (4).
