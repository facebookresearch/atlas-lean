# Minty range characterization in a Hilbert space

For a monotone relation A⊂H×H in a real Hilbert space, the following are equivalent: A is maximal monotone; ran(I+λA)=H for some λ>0; ran(I+λA)=H for every λ>0.

## Proof sketch

Fix λ. The Cayley map on ran(I+λA) is nonexpansive. Kirszbraun extends it to G:H→H. The relation consisting of ((z+Gz)/2,(z-Gz)/(2λ)), z∈H, is monotone by the same squared-norm identity and contains A. Maximality makes this the original graph, giving the full range. Conversely, for a point (x,a) monotonically related to A, full range gives (y,b)∈A with y+λb=x+λa. Then ⟨a-b,x-y⟩=-λ||a-b||²≥0 forces a=b and x=y; the maximal graph test finishes.

## Depends on

- [Maximality of a monotone relation](maximal-monotone-dual-relation.md)
- [Hilbert relations and dual-pairing monotonicity](hilbert-riesz-monotone-transport.md)

## Proof depends on

- [The Cayley contraction of a monotone Hilbert relation](monotone-cayley-contraction.md)
- [Kirszbraun extension theorem](../../../hilbert-spaces/kirszbraun-theorem/kirszbraun-general.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), Theorem1.2, printed p.179; parameter λ by positive scaling.
- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer,2011, DOI10.1007/978-0-387-70914-7 — [source edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Problem32C, the Hilbert Kirszbraun extension route, printed p.485.
