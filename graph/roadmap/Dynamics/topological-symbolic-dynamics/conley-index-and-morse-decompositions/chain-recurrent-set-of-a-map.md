# Chain recurrent set of a continuous map

A point is chain recurrent when, for every error size, it can return to itself along an orbit that is allowed small jumps; the chain recurrent set splits into chain classes of mutually reachable points.

Let $(X,d)$ be a compact metric space and let $f : X \to X$ be continuous. For $x, y \in X$ and $\varepsilon > 0$, an *$\varepsilon$-pseudo-orbit from $x$ to $y$* is a finite sequence $(x_0, x_1, \dots, x_m)$ in $X$ with $m \ge 1$, $x_0 = x$, $x_m = y$ and

$$d(f(x_k), x_{k+1}) < \varepsilon \qquad (k = 0, 1, \dots, m-1).$$

Write $x \succ y$ if for every $\varepsilon > 0$ there is an $\varepsilon$-pseudo-orbit from $x$ to $y$. A point $x$ is *chain recurrent* if $x \succ x$, and the *chain recurrent set* of $f$ is

$$R(X,f) = \{x \in X : x \succ x\}.$$

For $x, y \in R(X,f)$ write $x \sim y$ if $x \succ y$ and $y \succ x$. Since pseudo-orbits can be concatenated, $\succ$ is transitive, so $\sim$ is an equivalence relation on $R(X,f)$; its classes are the *chain classes* (chain transitive components) of $f$. Every periodic point of $f$ is chain recurrent, because a true orbit is an $\varepsilon$-pseudo-orbit for every $\varepsilon > 0$.

For flows, a related notion with chains whose legs last at least a given time is [Is Chain Recurrent](../../../Biology/mathematical-neuroscience/part-01/weak-chimeras-in-phase-oscillator-networks/is-chain-recurrent.md).

## Remarks

The source's claims beyond the statement above. Norton (§5, p. 592) states that the chain recurrent set is closed and invariant, contains every omega-limit set $\omega(x)$, and satisfies $R(R(Y)) = R(Y)$ for every invariant set $Y$; he refers to Conley's CBMS monograph and other works for proofs. His examples on the circle (§5, pp. 591–592) show that the chain recurrent set can be the whole space while only two points are periodic.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. E. Norton, "The fundamental theorem of dynamical systems", Commentationes Mathematicae Universitatis Carolinae 36 (1995), no. 3, 585–597, §5, pp. 590–592 (ε-pseudo-orbits, the relation written $x > y$ in the source, chain recurrent points, the notation $R(X,f)$, chain classes and chain transitivity), <http://dml.cz/dmlcz/118787>.
