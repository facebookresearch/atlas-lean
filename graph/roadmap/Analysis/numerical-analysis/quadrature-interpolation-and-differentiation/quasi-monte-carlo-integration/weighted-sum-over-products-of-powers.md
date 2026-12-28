# A weighted sum over products of powers below a bound

Let $k\ge1$, let $b_1,\ldots,b_k\ge2$ be integers and let $n\ge1$ be an integer. For $i=1,\ldots,k$ let $c_i\ge0$ be a real number and let $c_0^{(i)},c_1^{(i)},\ldots$ be nonnegative real numbers with $c_0^{(i)}\le1$ and $c_j^{(i)}\le c_i$ for $j\ge1$. Then

$$
\sum_{\substack{j_1,\ldots,j_k\ge0\\ b_1^{j_1}\cdots b_k^{j_k}\le n}}\;\prod_{i=1}^kc_{j_i}^{(i)}\le\frac1{k!}\prod_{i=1}^k\Bigl(c_i\frac{\log n}{\log b_i}+k\Bigr).
$$

## Depends on

None.

## Proof depends on

- [Counting products of powers below a bound](counting-products-of-powers.md)

## Sources

- H. Faure and C. Lemieux, Low-discrepancy sequences: Atanassov's methods revisited, *Mathematics and Computers in Simulation* 132 (2017), 236–256, [publisher's in-press version on the author's page](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf): §2, Lemma 3 with (2), pp. 3–4.
