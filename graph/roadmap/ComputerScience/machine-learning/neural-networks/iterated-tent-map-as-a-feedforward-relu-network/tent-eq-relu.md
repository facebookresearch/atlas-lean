# The tent map as a composition of ReLUs

For every real $x$, the tent map satisfies
$\mathrm{tent}(x) = \mathrm{relu}(2\,\mathrm{relu}(x) - 4\,\mathrm{relu}(x - 1/2))$, where
$\mathrm{relu}(t) = \max(t, 0)$ is the ReLU.

## Sources

- M. Telgarsky, Deep learning theory lecture notes, version 2021-10-27 v0.0-e7150f2d (alpha), https://mjt.cs.illinois.edu/dlt/index.pdf, Section 5.1, Remark 5.3, for the construction with two inner units on $[0, 1]$.
