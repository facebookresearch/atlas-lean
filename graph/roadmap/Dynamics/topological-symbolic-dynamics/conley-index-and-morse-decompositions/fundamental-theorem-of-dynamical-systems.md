# Conley's fundamental theorem of dynamical systems for continuous maps

Every continuous map of a compact metric space has a complete Lyapunov function: a continuous function that strictly decreases along the map off the chain recurrent set and whose level sets on the chain recurrent set are exactly the chain classes, so the space splits into a chain recurrent part and a gradient-like part.

Let $(X,d)$ be a compact metric space and let $f : X \to X$ be continuous. Let $R(X,f)$ be its chain recurrent set and $\sim$ the chain equivalence on $R(X,f)$, as in [Chain recurrent set of a continuous map](chain-recurrent-set-of-a-map.md). A *complete Lyapunov function* for $f$ is a continuous function $g : X \to \mathbb{R}$ such that

1. $g(f(x)) < g(x)$ for every $x \in X \setminus R(X,f)$;
2. $g(R(X,f))$ is a compact nowhere dense subset of $\mathbb{R}$; and
3. for all $x, y \in R(X,f)$: $g(x) = g(y)$ if and only if $x \sim y$.

**Theorem (Conley; Norton's form for maps).** Every continuous map $f$ of a compact metric space $X$ has a complete Lyapunov function $g : X \to \mathbb{R}$.

## Remarks

The source's claims beyond the statement above. Norton (§6, p. 594) builds $g$ from an enumeration $A_1, A_2, \dots$ of the attractors of $f$, which are countably many by [Attractors of a continuous map and the chain recurrent set](attractors-and-chain-recurrence-for-maps.md): with $g_k$ the function of [Lyapunov function for an attractor of a continuous map](lyapunov-function-for-an-attractor-of-a-map.md) for the pair $(A_k, A_k^*)$, one may take

$$g(x) = \sum_{k} \frac{2\, g_k(x)}{3^k},$$

the sum running over the indices $k \ge 1$ of the enumeration, a finite sum when $f$ has only finitely many attractors.

He presents the statement as Theorem 2 (§3, p. 587), the version for maps of Conley's decomposition theorem, and records Conley's original version for flows as Theorem 1 (§3, p. 586): for a flow on a compact metric space, the points split into the chain recurrent ones and the rest, on which the flow runs downhill for a continuous function. Moeckel (§0, p. 227) describes the flow version as the existence of a continuous Lyapunov function that strictly decreases along every orbit that is not chain recurrent, where the chain recurrent set is compact and invariant and the flow is chain transitive on each of its components. Norton also notes (§6, p. 594) that the order in which a complete Lyapunov function arranges the chain classes is not unique, though every such arrangement is compatible with the pseudo-orbit relation $\succ$.

## Depends on

- [Chain recurrent set of a continuous map](chain-recurrent-set-of-a-map.md)

## Proof depends on

- [Attractors of a continuous map and the chain recurrent set](attractors-and-chain-recurrence-for-maps.md)
- [Lyapunov function for an attractor of a continuous map](lyapunov-function-for-an-attractor-of-a-map.md)

## Sources

- D. E. Norton, "The fundamental theorem of dynamical systems", Commentationes Mathematicae Universitatis Carolinae 36 (1995), no. 3, 585–597, §3, pp. 586–587 (Theorems 1 and 2) and §6, p. 594 (definition of a complete Lyapunov function, Lemma, Theorem 4 and the series for $g$), <http://dml.cz/dmlcz/118787>.
- R. Moeckel, "Morse decompositions and connection matrices", Ergodic Theory and Dynamical Systems 8* (1988), 227–249, §0, p. 227 (Conley's decomposition of a flow on a compact metric space into a chain recurrent part and a gradient-like part), <https://doi.org/10.1017/S0143385700009445>.
