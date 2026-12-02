# Two utility representations differ by a strictly increasing map

Let $\succsim$ be a complete and transitive preference relation on a set $X$, and let $u, v : X \to \mathbb{R}$ both represent it, that is, $x \succsim y \iff u(x) \ge u(y)$ and $x \succsim y \iff v(x) \ge v(y)$ for all $x, y \in X$. Then there is an order isomorphism $f$ from the set $u(X)$ of attained values of $u$ onto the set $v(X)$ of attained values of $v$ such that $f(u(x)) = v(x)$ for every $x \in X$; in particular $f$ is strictly increasing and $v = f \circ u$. Proof: $u(x) = u(y)$ means $x \sim y$, so $v(x) = v(y)$; and $u(x) > u(y)$ means $x \succ y$, so $v(x) > v(y)$.

## Remarks

Conversely, composing a representation with a strictly increasing function $g : \mathbb{R} \to \mathbb{R}$ gives another representation of the same preference ([Ordinal invariance of utility representations](comp-strict-mono.md)).

## Sources

- L. Blume, *Ordinal Representations*, lecture notes, Cornell University, §1, Definitions 1 and 2, <https://www.cs.cornell.edu/courses/cs576/2006fa/576blumenotes1.pdf>. The source states a special case or part of the statement; the rest is derived on this page.
