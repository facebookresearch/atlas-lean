# Statistical parity up to the maximal bias

Let `M` be a classifier on a finite outcome
set that is individually fair with respect to a task metric `d` (every row a probability
distribution and `tvDist (M x) (M y) ≤ d x y`), and let `S` and `T` be probability
distributions on a finite set of individuals (nonnegative entries summing to `1`). Then the
total variation distance between the outcome distributions `S ᵥ* Matrix.of M` and
`T ᵥ* Matrix.of M`, with entries `∑ x, S x * M x o` and `∑ x, T x * M x o`, is at most
`maximalBias d S T`: `M` satisfies statistical parity between `S` and `T` up to the maximal
bias, although the maximal bias only ranges over classifiers with two outcomes (Dwork et al.
(2012), Lemma 3.1 for `D = D_tv`).
