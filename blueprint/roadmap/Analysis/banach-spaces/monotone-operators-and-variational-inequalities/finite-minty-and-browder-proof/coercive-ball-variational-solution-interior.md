# A coercive ball variational solution is an interior zero

Let E be real reflexive Banach and A:E→E* norm-continuous, monotone and coercive in the displayed dual-pairing sense. Choose R0>0 so ⟨Av,v⟩>0 whenever ||v||≥R0. On any closed ball of radius R>R0 the variational inequality has a solution u with $\lVert u\rVert<R_{0}$, and necessarily Au=0.

## Proof sketch

Existence follows from the continuous variational inequality on the closed ball. Test its inequality with0 to obtain ⟨Au,u⟩≤0, so coercivity forces $\lVert u\rVert<R_{0}$. For each w∈E choose ε>0 small enough that u±εw lie in the ball. Testing both points gives ±⟨Au,w⟩≥0. Hence Au annihilates every w, so Au=0. Applying this to A-f proves surjectivity of A.

## Depends on

- [Monotone maps into a dual space](../../../banach-spaces/monotone-operators-and-variational-inequalities/monotone-map.md)

## Proof depends on

- [A continuous monotone map solves the strong variational inequality](continuous-minty-variational-inequality.md)

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [source edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Problem31(B2)–(B3) and partial solution, printed pp.484 and555.
