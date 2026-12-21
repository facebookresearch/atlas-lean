# Reordering an absolutely convergent complex product

Let $(a_n)_{n\ge1}$ be complex and suppose the product of $1+a_n$ converges absolutely to $L\in\mathbb C$. For any bijection $\sigma$ of the positive integers, $\prod_{n\ge1}(1+a_{\sigma(n)})$ also converges absolutely to $L$, including when $L=0$.

## Depends on

- [Convergence and absolute convergence of a complex product](convergence-of-complex-partial-products.md): both the convergence test for positive comparison factors and the complex limit are at issue.
- [Bijective function](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md): every original index occurs once in the new order.

## Proof depends on

- [Linear lower bound for the exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md): each reordered positive partial product is at most $\exp(\sum_n|a_n|)$: the sum is finite because the original positive partial products dominate their singleton terms. The reordered positive products are increasing, so they have a finite limit.
- [An absolutely convergent complex product can vanish only at a zero factor](a-zero-limit-requires-a-zero-factor.md): if the original limit is zero, the permutation eventually includes a zero factor and every subsequent partial product vanishes.
- [The logarithmic series of an absolutely convergent product](logarithmic-representation-in-the-right-half-plane.md): for a nonzero limit there are no zero factors. Set aside the same finitely many indices in both orders so that all remaining factors have positive real part. Their principal logarithms form an absolutely convergent series. Once a reordered prefix contains a prescribed original prefix, the difference between its logarithmic sum and the full sum is bounded by the absolute tail of that prefix. Thus the logarithmic sum, its exponential, and the product after restoring the finite factors are unchanged.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=195), v1.10 (November 5, 2026), §8.1, [Proposition 8.1.5 and its proof](https://www.jirka.org/ca/ca.pdf#page=198), p. 198, using Propositions 8.1.2–8.1.4, pp. 196–197.
