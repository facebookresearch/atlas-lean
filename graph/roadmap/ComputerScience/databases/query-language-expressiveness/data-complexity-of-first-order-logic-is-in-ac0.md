# The data complexity of first-order logic is in AC0

**Theorem (Libkin, Theorem 6.4 and Corollary 6.5).** Let $\sigma$ be a finite relational vocabulary and
$\Phi$ a first-order sentence over $\sigma$. There is a family $(C_m)_{m \ge 0}$ of Boolean circuits with
and, or and not gates, the and and or gates of unbounded fan-in, where $C_m$ has $m$ inputs, such that:

- for every finite $\sigma$-structure $\mathcal A$ and every order of its universe, $C_m$ outputs $1$ on the
  bit string $\mathrm{enc}(\mathcal A)$, of length $m = \lVert \mathcal A \rVert$, exactly when
  $\mathcal A \models \Phi$ (the encoding is the one of
  [data, expression and combined complexity](data-expression-and-combined-complexity.md));
- $C_m$ outputs $0$ on every input when $m$ is not the length of the encoding of any $\sigma$-structure;
- the size of $C_m$ is bounded by a polynomial in $m$, and the depth of every $C_m$ is $O(\lVert \Phi \rVert)$,
  a bound that does not depend on $m$.

Hence the language $\{\mathrm{enc}(\mathcal A) \mid \mathcal A \models \Phi\}$ is in
[$\mathsf{AC}^0$](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)
(no uniformity required), and the data complexity of first-order logic is in $\mathsf{AC}^0$.

The source proves this for the larger logic $\mathrm{FO}(\mathrm{All})$, which may also use arbitrary
numerical predicates on the positions of the elements in the chosen order.

## Remarks

The source's claims beyond the statement above. Libkin also states that the data complexity of first-order
logic is in uniform $\mathsf{AC}^0$, the class of the structures definable in first-order logic with
addition and multiplication as ternary predicates on the positions (Section 6.4, Definition 6.10, and the
opening of Section 6.5, pp. 95 and 99). Abiteboul, Hull and Vianu state that every relational calculus
query is in $\mathsf{AC}^0$, with a proof sketch through the relational algebra (Theorem 17.1.2, p. 432,
whose details are left to Exercise 17.2). Arenas et al. state the same bound for first-order
query evaluation in data complexity without proof (Chapter 7, pp. 56–57). By the theorem of Furst, Saxe and
Sipser and of Ajtai, parity is not in $\mathsf{AC}^0$ (Libkin, Theorem 6.7 and Corollary 6.8, p. 94); see
[parity is not in AC0](../../../TheoryOfComputation/circuit-complexity/lower-bounds-for-restricted-circuits/lower-bounds-for-ac0-circuits/parity-not-in-ac0.md).

## Depends on

- [Data, expression and combined complexity](data-expression-and-combined-complexity.md)
- [Logics on finite structures as query languages](../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/logics-on-finite-structures-as-query-languages.md)
- [The class $\mathsf{AC}^0$](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)

## Proof depends on

None.

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (author's copy), Section 6.2, Definitions 6.2 and 6.3, Theorem 6.4 with its proof and Corollary 6.5 (pp. 89–92). <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>
