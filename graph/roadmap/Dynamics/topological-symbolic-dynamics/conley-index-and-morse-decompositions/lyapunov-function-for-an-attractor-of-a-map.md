# Lyapunov function for an attractor of a continuous map

For each attractor of a continuous map of a compact metric space there is a continuous function that vanishes exactly on the attractor, equals one exactly on its complementary repeller, and strictly decreases along the map elsewhere.

Let $(X,d)$ be a nonempty compact metric space, let $f : X \to X$ be continuous, and let $A$ be an attractor for $f$ with complementary repeller $A^*$, as in [Attractors of a continuous map and the chain recurrent set](attractors-and-chain-recurrence-for-maps.md).

**Lemma.** There is a continuous function $g : X \to \mathbb{R}$ such that $g^{-1}(0) = A$, $g^{-1}(1) = A^*$, and

$$g(f(x)) < g(x) \qquad \text{for every } x \in X \setminus (A \cup A^*).$$

The repeller $A^*$ may be empty (when every point of $X$ is attracted to $A$); then the condition $g^{-1}(1) = A^*$ says that $g$ never takes the value $1$.

The flow analogue, for an attractor–repeller pair of an isolated invariant set, is [Attractor–repeller decomposition and its Lyapunov function](attractor-repeller-decomposition.md).

## Remarks

The source's claims beyond the statement above. Norton (§6, p. 594) describes the construction, taken from his own work: $g$ is obtained from sums of suprema, over iterates of $f$, of the function $x \mapsto d(x,A)/(d(x,A) + d(x,A^*))$, where $d(x,Y)$ is the distance from $x$ to $Y$. This description presupposes $A^* \neq \varnothing$, since otherwise the quotient is undefined.

## Depends on

- [Attractors of a continuous map and the chain recurrent set](attractors-and-chain-recurrence-for-maps.md)

## Proof depends on

None.

## Sources

- D. E. Norton, "The fundamental theorem of dynamical systems", Commentationes Mathematicae Universitatis Carolinae 36 (1995), no. 3, 585–597, §6, p. 594, Lemma, <http://dml.cz/dmlcz/118787>.
