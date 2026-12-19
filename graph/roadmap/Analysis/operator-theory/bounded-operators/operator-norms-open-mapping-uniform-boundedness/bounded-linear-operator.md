# Bounded linear operator between normed spaces, and its operator norm

Let $X$ and $Y$ be normed spaces over the same field $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$. A linear map $T\colon X \to Y$ is *bounded* if there is a constant $c \ge 0$ such that $\|Tx\| \le c\,\|x\|$ for every $x \in X$.

For a bounded linear map $T$, the set $\{\|Tx\| : x \in X,\ \|x\| \le 1\}$ is nonempty and bounded above by $c$. Its supremum

$$\|T\| = \sup\{\|Tx\| : x \in X,\ \|x\| \le 1\}$$

is the *operator norm* of $T$. The set of all bounded linear maps $X \to Y$ is denoted $\mathcal{B}(X, Y)$.

## Expansion

A good expansion of this node links each result it uses: Axiom of completeness: every nonempty set of reals that is bounded above has a least upper bound.

## Depends on

- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md)

## Sources

- John B. Conway, A Course in Functional Analysis, 2nd edition, Graduate Texts in Mathematics, vol. 96, Springer-Verlag, 1990.
