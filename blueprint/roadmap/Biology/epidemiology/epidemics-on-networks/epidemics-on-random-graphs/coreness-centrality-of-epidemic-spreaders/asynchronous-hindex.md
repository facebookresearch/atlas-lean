# Asynchronous H-index process

For a finite simple graph `G` and a schedule `σ : ℕ → V`,
`asynchronousHIndex G σ n` is the vector of values after `n` asynchronous updates: it starts
from the degrees, and step `n` replaces only the value at the scheduled vertex `σ n` by the
H-operator (`Finset.hIndex`) applied to the current values of its neighbours. All other
vertices keep their values, so neighbours may have been updated any number of times.

## Sources

- L. Lü, T. Zhou, Q.-M. Zhang and H. E. Stanley, Nature Communications 7 (2016) 10168, asynchronous updating Eq. (4).
