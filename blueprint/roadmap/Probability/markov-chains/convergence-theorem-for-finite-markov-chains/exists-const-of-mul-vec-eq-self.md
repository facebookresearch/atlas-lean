# Harmonic vectors of a finite irreducible stochastic matrix are constant

If `P` is
row-stochastic and irreducible and `P *ᵥ f = f`, there is a real number `c` such that
`f x = c` at every state `x`. No aperiodicity assumption is needed.

Choose a maximizer `x` of `f`. Every power of `P` is row-stochastic and still fixes `f`.
For any state `y`, irreducibility gives a positive power with strictly positive entry
from `x` to `y`. If `f y` were strictly less than `f x`, the average in row `x` of that
power would be strictly less than `f x`, a contradiction.

See Levin and Peres, *Markov Chains and Mixing Times*, second edition (2017),
[Lemma 1.16](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf).
