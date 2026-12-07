# Reduced homology of a wedge sum: for pointed spaces whose basepoints are closed and are deformation retracts of neighbourhoods, the inclusions induce an isomorphism $\bigoplus_\alpha \tilde H_n(X_\alpha) \cong \tilde H_n(\bigvee_\alpha X_\alpha)$, whose $\alpha$-coordinate is induced by the collapse onto $X_\alpha$

Let $(X_\alpha, x_\alpha)_{\alpha \in I}$ be a family of pointed topological spaces such that each $(X_\alpha, \{x_\alpha\})$ is a good pair. Let $\bigvee_\alpha X_\alpha$ be their wedge sum, with inclusions $i_\alpha\colon X_\alpha \to \bigvee_\beta X_\beta$ and collapse maps $r_\alpha\colon \bigvee_\beta X_\beta \to X_\alpha$, which are the identity on $X_\alpha$ and send every $X_\beta$ with $\beta \ne \alpha$ to $x_\alpha$. Then for every $n$, the homomorphism $\Phi\colon \bigoplus_\alpha \tilde H_n(X_\alpha) \to \tilde H_n(\bigvee_\alpha X_\alpha)$ given by $(c_\alpha)_\alpha \mapsto \sum_\alpha (i_\alpha)_* c_\alpha$ on integral reduced singular homology is an isomorphism. Its inverse is $c \mapsto ((r_\alpha)_* c)_\alpha$.

## Proof sketch

Each $\{x_\alpha\}$ is closed in $X_\alpha$ and has a neighborhood that deformation retracts onto it. Taking the disjoint union of these neighborhoods makes $(\bigsqcup X_\alpha, \bigsqcup \{x_\alpha\})$ a good pair, whose quotient is $\bigvee X_\alpha$. The quotient isomorphism for good pairs gives $H_n(\bigsqcup X_\alpha, \bigsqcup\{x_\alpha\}) \cong \tilde H_n(\bigvee X_\alpha)$. Relative singular homology of a disjoint union is the direct sum, and $H_n(X_\alpha, x_\alpha) \cong \tilde H_n(X_\alpha)$ by the reduced long exact sequence, since a point is contractible. By naturality of these sequences the composite is $\Phi$. Finally, $r_\alpha i_\beta$ is the identity for $\beta = \alpha$ and constant otherwise, and a constant map factors through a contractible point. So $(r_\alpha)_*\Phi$ is the $\alpha$-th projection, which identifies $\Phi^{-1}$.

## Expansion

A good expansion of this node links each result it uses: Direct sum $\bigoplus_\alpha A_\alpha$ of a family of abelian groups, with the summand inclusions $A_\beta \to \bigoplus_\alpha A_\alpha$; Good pair $(X, A)$: a nonempty closed subspace $A$ of a topological space $X$ that is a deformation retract of some neighbourhood of $A$ in $X$; Reduced homology groups H̃_n(X) of a nonempty space, from the augmented singular chain complex; Wedge sum of a family of pointed topological spaces; Additivity of singular homology: for a disjoint union of spaces (or of pairs) $\bigsqcup_\alpha X_\alpha$, the inclusions induce an isomorphism $\bigoplus_\alpha H_n(X_\alpha) \cong H_n(\bigsqcup_\alpha X_\alpha)$.

## Proof depends on

- [A contractible space has trivial reduced singular homology](contractible-reduced-homology-vanishes.md)
- [The homology of a good pair is the reduced homology of its quotient](good-pair-quotient-homology.md)
- [Naturality of the long exact sequence of a pair in singular homology: a map of pairs $f\colon (X, A) \to (Y, B)$ induces a commutative ladder between the long exact sequences, so the connecting homomorphisms satisfy $\partial \circ f_* = (f|_A)_* \circ \partial$](homology-long-exact-sequence-pair-naturality.md)
- [Long exact sequence of reduced homology of a pair: for a nonempty subspace $A$ of $X$, $\cdots \to \tilde H_n(A) \to \tilde H_n(X) \to H_n(X, A) \to \tilde H_{n-1}(A) \to \cdots$ is exact](reduced-homology-long-exact-sequence-pair.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
