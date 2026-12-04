# Extending a source map across cylinders

Let $k:M\to N$ be a cochain-algebra map between positive relative ordered free extensions, carrying the specified base of $M$ into the specified base of $N$. For chosen cylinders there is a cochain-algebra map $\widehat k:C(M)\to C(N)$ extending $k$ on both copies and satisfying $q_N\widehat k=kq_M$.

## Proof sketch

The two copies of $k$ agree on the amalgamated base and define the initial map. For a new suspension coordinate its prescribed differential is closed in the target difference ideal, since the two images agree after $q_N$. Contract that ideal to choose its image there. This extends the map on generators and respects all differential equations. The chosen images of suspension coordinates have zero diagonal, which proves the asserted diagonal equation. No unique or functorially chosen cylinder map is claimed.

## Depends on

- [An algebraic cylinder for a positive free extension](../cylinders-and-contractible-pairs/sullivan-algebraic-cylinder.md)
- [Maps of commutative cochain algebras](../algebra-and-generators/commutative-cochain-algebra-map.md)

## Proof depends on

- [The diagonal of a Sullivan cylinder](../cylinders-and-contractible-pairs/sullivan-cylinder-projection.md)
- [Maps from a free graded-commutative algebra](../algebra-and-generators/free-graded-algebra-map-extension.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Propositions3.1–3.3 pp283–284, extension by acyclicity of the difference ideal.
