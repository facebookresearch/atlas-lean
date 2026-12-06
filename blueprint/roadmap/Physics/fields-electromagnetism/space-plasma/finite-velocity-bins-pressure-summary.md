# Finite Velocity Bins pressure summary

Fix one position and time and a species mass `m > 0`. A finite list of velocity bins has
nonnegative real number-density weights, including any velocity-cell volume factor; a sample
of the distribution function at the bin center alone is not such a weight. Repeated velocities
are allowed, and real weights exclude infinite values.

The total density is `W`. Exactly when `W = 0`, the summary is empty and has no mean. When
`W > 0`, the summary is `(W, u, S)`, with the weighted mean `u` and the unnormalized centered
second moment `S`. There is no division of `S` by `W`, bin count, or a sample-size correction.
For the atomic measure `∑ a, w_a δ_{v_a}`, density is its zeroth moment, particle flux is `W u`,
and pressure is `m S`. A single positive bin has its bin velocity as mean and zero pressure.
These identities are exact for the atomic distribution; approximation of a continuous
distribution is a separate modeling choice.

[pebay]: https://www.osti.gov/servlets/purl/1427275
[fitzpatrick]: https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html

## Sources

- P. Pébay, T. B. Terriberry, H. Kolla and J. Bennett, *Numerically stable, scalable formulas for parallel and online computation of higher-order multivariate central moments with arbitrary weights*, Computational Statistics 31 (2016), [open manuscript][pebay], Eq. (3.14), §3.3, Eqs. (3.23)–(3.25); R. Fitzpatrick, *Plasma Physics*, [Moments of Distribution Function][fitzpatrick], Eqs. (4.6), (4.11)–(4.12).
