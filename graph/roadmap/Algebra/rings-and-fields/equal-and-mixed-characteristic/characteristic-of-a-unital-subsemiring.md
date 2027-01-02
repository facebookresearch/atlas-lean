# A unital subsemiring has the same characteristic

Let $R$ be a semiring with identity, not necessarily associative or commutative, and
let $S$ be a subsemiring containing the same identity. For every natural number $p$,

$$
\operatorname{char}(S)=p\quad\Longleftrightarrow\quad\operatorname{char}(R)=p.
$$

Here characteristic $p$ means that for each natural number $n$, the sum of $n$
copies of the identity vanishes exactly when $p$ divides $n$. This includes $p=0$.
The assertion applies in particular to a subring containing the identity of its
ambient ring.

## Sources

- Mathlib, [`SubsemiringClass.charP_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Subring.lean#L24-L27).
