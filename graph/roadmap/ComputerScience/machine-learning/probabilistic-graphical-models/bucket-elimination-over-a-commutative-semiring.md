# Bucket elimination over a commutative semiring

Let $(K, \oplus, \otimes)$ be a commutative semiring, let $X_1, \dots, X_n$ be variables with finite domains
of size at most $k$, and let $\varphi_1, \dots, \varphi_m$ be factors, each a table from assignments of
its scope to $K$. For an ordering $d$ with induced width $w^*(d)$ of the interaction graph, bucket
elimination along $d$ (multiply the factors in a variable's bucket and sum that variable out) computes
$\bigoplus_{x_1, \dots, x_n} \bigotimes_j \varphi_j$, and, when the eliminated variables are all but a
chosen one, the corresponding single-variable marginal. Every factor it creates has scope of size at
most $w^*(d)$ (at most $w^*(d) + 1$ before summing out), so it uses
$O\bigl((m + n)\, k^{w^*(d) + 1}\bigr)$ semiring operations and table entries; the dependence on the number
$m$ of input factors cannot be dropped, since every input factor is read.

## Remarks

The linked bounds on semiring operations and table entries give the $O$ form above for $k \ge 1$. For every $k$, the linked operation bound is $(m + 2n)\, k^{w^*(d) + 1} + (m + n)$.

## Depends on

- [Induced width of an ordering](induced-width-of-an-ordering.md)
- [Factor](variable-elimination-and-belief-propagation/factor.md)
- [Well-scoped factor](variable-elimination-and-belief-propagation/well-scoped.md)
- [Full marginal](variable-elimination-and-belief-propagation/full-marginal.md)
- [Primal graph](variable-elimination-and-belief-propagation/primal-graph.md)
- [Bucket elimination](variable-elimination-and-belief-propagation/bucket-elim.md)
- [Cost of a message entry](variable-elimination-and-belief-propagation/entry-cost.md)
- [Operation count of bucket elimination](variable-elimination-and-belief-propagation/bucket-elim-m-time.md)

## Proof depends on

- [Bucket elimination computes the full marginal, for every ordering](variable-elimination-and-belief-propagation/bucket-elim-eq-full-marginal.md)
- [Bucket elimination computes the marginal of the first variable](variable-elimination-and-belief-propagation/prod-pending-at-eq-marginal.md)
- [A bucket has at most $w^* + 1$ variables](variable-elimination-and-belief-propagation/card-insert-message-scope-le.md)
- [A message has at most $w^*$ variables](variable-elimination-and-belief-propagation/card-message-scope-le.md)
- [Bucket elimination uses $O((|F| + n) k^{w^* + 1})$ semiring operations](variable-elimination-and-belief-propagation/bucket-elim-m-time-le.md)
- [Bucket elimination uses $O((|F| + n) k^{w^* + 1})$ table entries](variable-elimination-and-belief-propagation/table-entries-le.md)

## Sources

- R. Dechter, *Bucket elimination: a unifying framework for reasoning*, Artificial Intelligence 113 (1999) 41–85, Section 4: algorithm elim-bel (Fig. 17), Theorem 3 (it computes the marginal, p. 58) and Theorem 4 (time and space exponential in $w^*(d)$, p. 61), for the sum-product case. The proof uses only commutativity, associativity and distributivity, so it applies verbatim in any commutative semiring. <http://ics.uci.edu/~dechter/publications/r76A.pdf>
