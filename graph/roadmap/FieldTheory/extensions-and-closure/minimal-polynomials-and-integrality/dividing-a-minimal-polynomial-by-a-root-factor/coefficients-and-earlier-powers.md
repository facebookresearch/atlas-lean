# Each quotient coefficient differs from a power by lower powers

Let $S$ be a commutative algebra over a commutative ring $R$ with identity, and let $x\in S$ be integral over $R$. Let $m_x\in R[T]$ be its chosen minimal polynomial and let $Q_x\in S[T]$ be the quotient of its coefficientwise image by $T-x$. Put $d=\operatorname{natdeg}(Q_x)$, with natural degree zero at the zero polynomial, and let $b_j$ denote its $j$th coefficient. For every $0\le i\le d$,

$$b_{d-i}-x^i\ \in\ \operatorname{span}_R\{x^j:0\le j<i\}\ \subseteq S.$$

The coefficient indices here run backwards from $d$, while the powers run upwards from $0$. The span at $i=0$ is the zero submodule.

## Sources

- Keith Conrad, [*The Different Ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf), author PDF of 28 September 2025 (SHA-256 `afc82d34f4e1cfc51a6701f4e724b0726ef0fb922cb227be5217fa22950be17c`), last paragraph of the proof of Theorem 3.7, p. 7, for the triangular change of generators for an algebraic integer. The pinned inclusion holds over any commutative base ring for an integral element.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [coeff_minpolyDiv_sub_pow_mem_span](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/MinpolyDiv.lean#L136 "coeff_minpolyDiv_sub_pow_mem_span").
