# Prime elements in a commutative monoid with zero

Let $M$ be a commutative monoid with zero. An element $p$ is **prime** if $p\ne0$, $p$ is not a unit, and for every $a,b\in M$,

$$p\mid ab\quad\Longrightarrow\quad p\mid a\ \text{or}\ p\mid b.$$

Here $p\mid a$ means $a=pc$ for some $c\in M$.

## Sources

- Katie Christensen, Ryan Gipson and Hamid Kulosman, [*A New Characterization of Principal Ideal Domains*](https://arxiv.org/pdf/1805.10374v1), arXiv:1805.10374v1, §1, p. 2, for the divisibility test on a nonzero nonunit of an integral domain. The pinned definition requires no addition or cancellation.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Prime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Prime/Defs.lean#L43 "Prime").
