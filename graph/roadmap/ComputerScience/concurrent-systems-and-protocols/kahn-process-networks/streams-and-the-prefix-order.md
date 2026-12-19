# Streams and the prefix order

For a set $D$, a *stream* over $D$ is a finite or countably infinite sequence of elements of $D$, the empty sequence $\Lambda$ included; $D^\omega$ is the set of streams. A stream has a value at each position before its end and none from its end on. For streams $X, Y \in D^\omega$, $X \sqsubseteq Y$ ($X$ is a *prefix* of $Y$) if every value of $X$ at a position $n$ is also the value of $Y$ at $n$, that is, if $X$ is an initial segment of $Y$.

## Remarks

The source's claims beyond the statement above. In the retypeset version, Kahn writes: "The relation $\subseteq$ defined by $X \subseteq Y$ iff $X$ is an initial segment of $Y$ is a partial order on $D^\omega$. The minimal element of $D^\omega$ is $\Lambda$." (Section 2.2.2; see also [Streams form a complete partial order](streams-form-a-complete-partial-order.md)). "A mapping $f$ from a complete partial order $A$ into a complete partial order $B$ is *continuous* iff, for any increasing chain $a$ of $A$ $f(\lim_A a) = \lim_B f(a)$" and "Note that a continuous mapping is also monotonic, i.e. $x \subseteq y \Rightarrow f(x) \subseteq f(y)$." (Section 2.2.4); see [ω-Scott-continuous maps](../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/omega-scott-continuous.md).

## Sources

- G. Kahn, "The semantics of a simple language for parallel programming", IFIP Congress 74, 1974; retypeset version read at <https://perso.ensta.fr/~chapoutot/various/kahn_networks.pdf>, Sections 2.2.2 ("Sequence domains") and 2.2.4 ("Continuous mappings").
