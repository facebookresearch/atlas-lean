# Small Doubling Affine Dimension

Suppose nonempty finite subsets of binary vector spaces with doubling at most `K ≥ 2` can
be covered by at most `exp (M * (log K) ^ c)` cosets of a subspace no larger than the set,
with one positive coefficient `M` for all such sets and bounds.

The exponent `c = 1` is the polynomial Freiman–Ruzsa (PFR) case of this hypothesis.
In arXiv:2306.13403v1 the covering bound is written `exp (O ((log K) ^ c))`.
The cutoff `K ≥ 2` makes the large-doubling convention explicit. For positive `c`,
the bound with fixed `M` tends to one as `K` decreases to one, but deleting zero from
a binary vector space gives doubling arbitrarily close to one while still requiring
at least two cosets of any subspace no larger than the set.

Then every nonempty finite subset of the integer lattice with doubling at most `K`
has a subset of relative size at least `exp (-C * (log K) ^ (2 - 1 / c))` whose real
affine dimension is at most `(40 / log 2) * log K`. The positive constant `C` is uniform
in the lattice dimension, the set and its doubling bound. Both estimates hold for
the same subset, which is nonempty by the relative-size bound. The lattice bound
may be less than two.
