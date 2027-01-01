# Pseudo-linear sets, semi-pseudo-linear sets and Petri sets

- A *monoid* of $\mathbb{Q}^n$ is a set $M$ with $0 \in M$ and $M + M \subseteq M$. The monoid $X^*$ *generated* by a set $X \subseteq \mathbb{Q}^n$ consists of $0$ and the finite sums of elements of $X$, and $M$ is *finitely generated* if $M = P^*$ for a finite set $P$.
- A vector $a \in M$ is *interior* to the monoid $M$ if for every $x \in M$ some integer $N \ge 1$ satisfies $N a \in x + M$; the *interior* $I(M)$ is the set of interior vectors.
- A set $L \subseteq \mathbb{Z}^n$ is *linear* if $L = b + M$ for some $b \in \mathbb{Z}^n$ and some finitely generated monoid $M \subseteq \mathbb{Z}^n$, and *semilinear* if it is a finite union of linear sets.
- A set $X \subseteq \mathbb{Z}^n$ is *pseudo-linear* if there are $b \in \mathbb{Z}^n$ and a finitely generated monoid $M \subseteq \mathbb{Z}^n$ with $X \subseteq b + M$ such that for every finite set $R \subseteq I(M)$ some $x \in X$ satisfies $x + R^* \subseteq X$. Then $M$ is a *linearizator* of $X$ and $b + M$ a *linearization* of $X$.
- A *semi-pseudo-linear* set is a finite union of pseudo-linear sets, and a *Petri set* is a set $X \subseteq \mathbb{Z}^n$ such that $X \cap S$ is semi-pseudo-linear for every semilinear set $S \subseteq \mathbb{Z}^n$.

Every linear set $b + M$ is pseudo-linear, with linearizator $M$ and linearization $b + M$, so every semilinear set is semi-pseudo-linear. A pseudo-linear set is nonempty, while a semi-pseudo-linear set may be empty, and since $\mathbb{Z}^n$ is linear every Petri set is semi-pseudo-linear. The set $\{x \in \mathbb{Z}^2 \mid 0 \le x[2] \le x[1] \le 2^{x[2]}\}$ is pseudo-linear with linearization $\{x \in \mathbb{Z}^2 \mid 0 \le x[2] \le x[1]\}$; its union with $\{(2^k, 0) \mid k \in \mathbb{N}\}$ is pseudo-linear with the same linearization but is not a Petri set.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Leroux, "The general vector addition system reachability problem by Presburger inductive invariants", *Logical Methods in Computer Science* 6(3:22), 2010, <https://arxiv.org/abs/1009.1076>, Section 4: monoids, interior vectors, linear and semilinear sets, pseudo-linear and semi-pseudo-linear sets, Example 4.3 and Remarks 4.4 and 4.5, pp. 9–10, and Section 6: Petri sets and Example 6.1, p. 13.
