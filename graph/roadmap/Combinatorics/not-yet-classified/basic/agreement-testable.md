# Agreement testability

A linear code $C \subseteq \mathbb{F}_2^r$ is agreement testable
with constant $\sigma \in \mathbb{R}$ if for all $r \times r$ arrays $f$ and $h$ over $\mathbb{F}_2$
such that every row of $f$ and every column of $h$ lies in $C$, there is an array $w$ whose rows and
columns all lie in $C$ with $\sigma r (a + b) \le e$, where $a$ is the number of rows in which $f$
and $w$ differ, $b$ the number of columns in which $h$ and $w$ differ, and $e$ the number of
positions in which $f$ and $h$ differ.

## Sources

- after the agreement testability parameter of Definition 3.6 of I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*, arXiv:2207.11929v1.
