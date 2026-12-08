# Eilenberg–MacLane symmetric sequence

For a commutative ring `R : Type`, `SymmetricSequence.eilenbergMacLane R` is the symmetric sequence in universe zero obtained by following `smashPowFunctor PointedSSet.circle` by `PointedSSet.reducedFree R`. At level $n$ this is the reduced free $R$-module on the $n$-fold smash power of the simplicial circle, with the symmetric group permuting the factors. The Day convolution instances equip this sequence with a commutative monoid structure.

## Sources

- M. Hovey, B. Shipley and J. Smith, [Symmetric spectra](https://doi.org/10.1090/S0894-0347-99-00320-3), JAMS13(2000), Example1.2.5.
