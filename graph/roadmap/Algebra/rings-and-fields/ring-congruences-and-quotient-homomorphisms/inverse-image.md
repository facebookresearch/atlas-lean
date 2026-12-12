# Pulling a congruence back along an operation-preserving map

Let $R$ and $S$ each have two binary operations $+$ and $\cdot$. Suppose $f:R\to S$ preserves both. Given a congruence $D$ on $S$, its **pullback** is the congruence on $R$ defined by

$$
 x\mathrel{f^*D}y\quad\Longleftrightarrow\quad f(x)\mathrel D f(y).
$$

No other operations, algebraic laws or bijectivity assumptions on $f$ are needed.

## Sources

- Stanley Burris and H. P. Sankappanavar, [*A Course in Universal Algebra*](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), Millennium Edition, 2012 update, Chapter II, Definitions 5.1 and 6.1, pp. 35 and 42–43, for congruence compatibility and preservation of operations, and Theorem 6.20, proof on p. 50, for the inverse-image construction along a quotient. The pinned definition allows any operation-preserving map of the indicated types, including empty carriers.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RingCon.comap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Congruence/Defs.lean#L152 "RingCon.comap").
