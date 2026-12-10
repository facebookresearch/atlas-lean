# Map $f_*\colon \pi_n(X, A, x_0) \to \pi_n(Y, B, f(x_0))$ induced on relative homotopy groups by a map of pairs $f\colon (X, A) \to (Y, B)$, $[g] \mapsto [f \circ g]$, a homomorphism for $n \ge 2$

Let $(X, A)$ and $(Y, B)$ be pairs of topological spaces, let $x_0 \in A$, and let $f\colon X \to Y$ be a continuous map with $f(A) \subseteq B$, so that $f$ is a map of pairs $(X, A) \to (Y, B)$ sending $x_0$ to $f(x_0) \in B$. Let $n \ge 1$. The *induced map* $f_*\colon \pi_n(X, A, x_0) \to \pi_n(Y, B, f(x_0))$ sends the class $[g]$ of a map of triples $g\colon (D^n, S^{n-1}, s_0) \to (X, A, x_0)$ to the class $[f \circ g]$ of the map of triples $f \circ g\colon (D^n, S^{n-1}, s_0) \to (Y, B, f(x_0))$. This is well defined because composing a homotopy through maps of triples into $(X, A, x_0)$ with $f$ gives a homotopy through maps of triples into $(Y, B, f(x_0))$. It sends the class of the constant map at $x_0$ to the class of the constant map at $f(x_0)$. For $n \ge 2$, $f_*$ is a group homomorphism for the group structures on the relative homotopy groups, because composing with $f$ commutes with the formula that defines the sum: if $h$ is the map of triples built from $g$ and $g'$ that represents $[g] + [g']$, then $f \circ h$ is the map built in the same way from $f \circ g$ and $f \circ g'$. For $n = 1$, $f_*$ is a map of pointed sets.

## Expansion

A good expansion of this node links each result it uses: Map of pairs of topological spaces $f\colon (X, A) \to (Y, B)$: a continuous map $f\colon X \to Y$ with $f(A) \subseteq B$.

## Depends on

- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [The composite of two continuous maps is continuous](../../../topological-spaces/continuity-at-a-point-and-on-a-set/continuous-maps-composite-continuous.md)
- [Multiplication-preserving maps and group homomorphisms](../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Relative homotopy groups of a pair of spaces](relative-homotopy-group.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
