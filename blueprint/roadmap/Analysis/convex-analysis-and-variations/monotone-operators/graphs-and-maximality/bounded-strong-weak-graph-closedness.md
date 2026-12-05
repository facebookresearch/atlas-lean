# Bounded strong-weak limits stay in a maximal monotone graph

For nets indexed by a nonempty directed set, let (x_i,a_i)∈A be a net with x_i→x in norm, ||a_i||≤M for one finite M, and ⟨a_i,h⟩→⟨a,h⟩ for every h∈H. If A is maximal monotone, then (x,a)∈A.

## Proof sketch

For a fixed (y,b)∈A, decompose ⟨a_i-b,x_i-y⟩ into ⟨a_i-b,x-y⟩+⟨a_i-b,x_i-x⟩. The first term converges by the assumed scalar pairings; the second has absolute value at most (M+||b||)||x_i-x|| and tends to zero. The limit is therefore nonnegative for every graph pair. The maximal graph test proves membership.

## Depends on

- [Maximality of a monotone relation](maximal-monotone-dual-relation.md)
- [Hilbert relations and dual-pairing monotonicity](hilbert-riesz-monotone-transport.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), Equation(1.6), printed p.179; direct bounded-limit consequence.
