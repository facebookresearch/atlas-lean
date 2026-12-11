# Sir Jump Rate

SIR jump intensities from $x = (S, I)$ to `y` at time `t`: $\beta(t) S I$ for an infection $y =
(S - 1, I + 1)$ when $S > 0$, $\gamma(t) I$ for a removal $y = (S, I - 1)$ when $I > 0$, and $0$ for
every other pair. The infection convention is $\beta(t) S I$, without division by the population
size; in a closed population of size `N` the unrecorded removed count is $N - S - I$.
