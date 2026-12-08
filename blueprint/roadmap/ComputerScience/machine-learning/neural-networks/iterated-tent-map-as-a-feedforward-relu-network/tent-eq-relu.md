# The tent map as a composition of ReLUs

For every real $x$, the tent map satisfies
$\mathrm{tent}(x) = \mathrm{relu}(2\,\mathrm{relu}(x) - 4\,\mathrm{relu}(x - 1/2))$, where
$\mathrm{relu}(t) = \max(t, 0)$ is the ReLU.

## Sources

- M. Telgarsky, Deep learning theory lecture notes, https://mjt.cs.illinois.edu/dlt/, Section 5, Remark 5.3, for the construction with two inner units on $[0, 1]$.
