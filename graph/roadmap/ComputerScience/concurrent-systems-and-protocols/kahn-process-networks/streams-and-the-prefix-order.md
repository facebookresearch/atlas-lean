# Streams and the prefix order

For a set $D$, a *stream* over $D$ is a finite or countably infinite sequence of elements of $D$, the empty sequence $\Lambda$ included; $D^\omega$ is the set of streams. A stream has a value at each position before its end and none from its end on. For streams $X, Y \in D^\omega$, $X \sqsubseteq Y$ ($X$ is a *prefix* of $Y$) if every value of $X$ at a position $n$ is also the value of $Y$ at $n$, that is, if $X$ is an initial segment of $Y$.

## Remarks

The source's claims beyond the statement above. The empty stream is least in prefix order (Kahn, Section 2.2.2; see also [Streams form a complete partial order](streams-form-a-complete-partial-order.md)), and preservation of increasing sequential suprema implies monotonicity by the two-value chain (Section 2.2.4; see [ω-Scott-continuous maps](../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/omega-scott-continuous.md)).

## Sources

- G. Kahn, "The semantics of a simple language for parallel programming", IFIP Congress 74, 1974; retypeset version read at <https://perso.ensta.fr/~chapoutot/various/kahn_networks.pdf>, Sections 2.2.2 ("Sequence domains") and 2.2.4 ("Continuous mappings").
