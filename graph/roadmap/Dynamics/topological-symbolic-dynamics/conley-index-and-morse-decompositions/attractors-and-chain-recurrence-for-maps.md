# Attractors of a continuous map and the chain recurrent set

A continuous map of a compact metric space has at most countably many attractors, and its chain recurrent set is the intersection, over all attractors, of the union of the attractor with its complementary repeller.

Let $(X,d)$ be a nonempty compact metric space, let $f : X \to X$ be continuous, write $f^k$ for the $k$-fold iterate of $f$ ($k \ge 0$) and $\overline{Y}$ for the closure of $Y \subseteq X$, and let $R(X,f)$ be the chain recurrent set of [Chain recurrent set of a continuous map](chain-recurrent-set-of-a-map.md). The *omega-limit set* of $Y \subseteq X$ is

$$\omega(Y) = \bigcap_{m \ge 0} \overline{\bigcup_{k \ge m} f^k(Y)},$$

and $\omega(x) = \omega(\{x\})$. A set $A \subseteq X$ is an *attractor* for $f$ if

1. $A$ is nonempty, compact and invariant, that is, $f(A) = A$; and
2. there is a neighborhood $U$ of $A$ in $X$ with $\omega(U) = A$.

The *domain of attraction* of an attractor $A$ is $D(A) = \{x \in X : \omega(x) \subseteq A\}$, and the *repeller complementary to* $A$ is $A^* = X \setminus D(A) = \{x \in X : \omega(x) \not\subseteq A\}$.

**Theorem (Conley).** The set of attractors of $f$ is countable, and

$$R(X,f) = \bigcap \{A \cup A^* : A \text{ an attractor for } f\}.$$

## Remarks

The source's claims beyond the statement above. Norton (§6, p. 593) notes that for every attractor $A$ and every $x \in X$, either $\omega(x) \subseteq A$ or $\omega(x) \cap A = \varnothing$, and that the symmetry known for flows, where the dual repeller is an attractor of the reversed flow, does not carry over to maps. The attractor definition is Conley's for flows, as adapted by McGehee to continuous maps; Norton refers to Conley, Franks, Hurley and his own thesis for proofs of the theorem in various settings.

## Depends on

- [Chain recurrent set of a continuous map](chain-recurrent-set-of-a-map.md)

## Proof depends on

None.

## Sources

- D. E. Norton, "The fundamental theorem of dynamical systems", Commentationes Mathematicae Universitatis Carolinae 36 (1995), no. 3, 585–597, §4, p. 588 (definition of the omega-limit set of a set) and §6, p. 593 (definition of an attractor, domain of attraction and complementary repeller; Theorem 3), <http://dml.cz/dmlcz/118787>.
