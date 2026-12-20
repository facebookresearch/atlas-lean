# Dominant Taylor Singularity

A dominant singularity of the Taylor series `p` at the origin is a point `ζ` on its
circle of convergence that admits no holomorphic continuation. The radius of convergence
must be positive and finite: zero and infinity both have real image zero under `toReal`.
A continuation is a holomorphic `g` on some open disc of positive radius about `ζ` agreeing
with the sum `p.sum` at every point of that disc inside the convergence disc. No agreement
is required at points outside the convergence disc.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009, §IV.3.1, Definition IV.4, p. 239, and p. 242, https://ac.cs.princeton.edu/home/AC.pdf; Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, §3.2, Definition 3.3, p. 79, https://acsvproject.com/PemantleWilsonMelczer23.pdf.
