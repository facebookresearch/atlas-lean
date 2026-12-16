# Effective closure of P-recursive sequences under sum, Hadamard product, and Cauchy product

P-recursive sequences over a field $K$ of characteristic $0$ are effectively closed under pointwise addition, pointwise (Hadamard) multiplication, and Cauchy convolution, equivalently closing D-finite series under Hadamard product.

Let $K$ be a field of characteristic $0$, and let $(a_n)_{n \ge 0}$ and $(b_n)_{n \ge 0}$ be P-recursive sequences over $K$ satisfying nontrivial recurrences of orders $d_1$ and $d_2$ with leading polynomials $P_{d_1}(n) \neq 0$ and $Q_{d_2}(n) \neq 0$. Let $N_0 \in \mathbb{N}$ exceed all nonnegative integer roots of $P_{d_1}$ and $Q_{d_2}$.

1. **Pointwise sum:** The sequence $c_n = a_n + b_n$ is P-recursive of order at most $d_1 + d_2$ (working in the space of shifted tails over $K(n)$ for $n \ge N_0$, and multiplying the resulting recurrence by $\prod_{k=0}^{N_0 - 1} (n - k)$ so it holds for all $n \ge 0$).
2. **Hadamard (pointwise) product:** The sequence $h_n = a_n b_n$ is P-recursive of order at most $d_1 d_2$: for $n \ge N_0$, every shift $a_{n + k} b_{n + k}$ expresses as a $K(n)$-linear combination of the $d_1 d_2$ products $\{a_{n + i} b_{n + j} : 0 \le i < d_1,\, 0 \le j < d_2\}$, so $h_n, h_{n + 1}, \dots, h_{n + d_1 d_2}$ are linearly dependent over $K(n)$; clearing denominators and multiplying by $\prod_{k=0}^{N_0 - 1} (n - k)$ yields a valid recurrence for all $n \ge 0$. Via Stanley's equivalence, the Hadamard product $\sum_{n \ge 0} a_n b_n x^n$ of two D-finite series is D-finite.
3. **Cauchy convolution:** The convolution sequence $w_n = \sum_{k=0}^{n} a_k b_{n - k}$ has generating function $\bigl(\sum_{n \ge 0} a_n x^n\bigr)\bigl(\sum_{n \ge 0} b_n x^n\bigr)$, which is D-finite by product closure of D-finite series, so $(w_n)_{n \ge 0}$ is P-recursive by Stanley's equivalence.

## Remarks

The rational special case of Hadamard-product closure is given on [Hadamard products of rational series](../../../Algebra/polynomials/rational-functions-and-rational-power-series/binomial-convolutions-of-rational-power-series/hadamard-product-rational.md).

## Depends on

- [P-recursive sequence over a field of characteristic zero](p-recursive-sequence-over-field.md)
- [Stanley's equivalence between D-finite power series and P-recursive sequences](stanley-dfinite-precursive-equivalence.md)
- [Effective closure of D-finite series under sum, product, derivative, and integral](dfinite-closure-sum-cauchy-derivative.md)

## Proof depends on

- [P-recursive sequence over a field of characteristic zero](p-recursive-sequence-over-field.md)
- [Stanley's equivalence between D-finite power series and P-recursive sequences](stanley-dfinite-precursive-equivalence.md)
- [Effective closure of D-finite series under sum, product, derivative, and integral](dfinite-closure-sum-cauchy-derivative.md)

## Sources

- R. P. Stanley, "Differentiably finite power series," *European J. Combin.* 1 (1980), 175–188 (Theorem 2.3 and Proposition 2.6), <https://doi.org/10.1016/S0195-6698(80)80051-5>.
- R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999), Theorems 6.4.9 and 6.4.12 (§6.4), <https://doi.org/10.1017/CBO9780511609589>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 7 (§7.3), <https://doi.org/10.1007/978-3-7091-0445-3>.
