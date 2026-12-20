# A counting sieve for consecutive translates

Let $\mathbb F_q$ have characteristic $p$, fix an integer $3\le n\le p$, and let $e$ be a positive divisor of $q-1$. For a positive divisor $b$ of $q-1$, call $x\in\mathbb F_q$ **$b$-free** if $x\ne0$ and no representation $x=y^d$ with $y\in\mathbb F_q$ and a positive divisor $d$ of $b$ has $d>1$.

Write $N_n(b)$ for the number of starting points $a\in\mathbb F_q$ for which all $n$ terms $a+j-1$, $1\le j\le n$, are $b$-free. The shifts use the field unit. Let $P$ consist of the primes dividing $q-1$ but not $e$, and put $s=|P|$. For $\ell\in P$, let $N_{j,\ell}(e)$ count starting points with the $\ell e$-free condition at position $j$ and the $e$-free condition at each other position.

Then, with subtraction in the integers,

$$
N_n(q-1)\ \ge\ \sum_{j=1}^n\sum_{\ell\in P} N_{j,\ell}(e) -(ns-1)N_n(e).
$$

For $s=0$ the double sum is empty and $ns-1=-1$.

## Depends on

- [Finite fields](../../../finite-field-existence.md) and [cardinality of a finite set](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md) give the domain and the counts of starting points.
- [Prime numbers](../../../../../NumberTheory/primes-primality/prime-number.md) index the extra conditions.

## Proof depends on

- The $b$-free condition depends only on the [radical of $b$](../../../../../RingTheory/factorization-domains/radicals-and-prime-factors-of-elements/element-radical.md), the product of its distinct prime divisors (Cohen, Oliveira e Silva and Trudgian, §2, p. 2).
- For the counting argument, see Cohen, Oliveira e Silva and Trudgian, Lemma 5, inequality (4).

## Sources

- Stephen D. Cohen, Tomás Oliveira e Silva and Tim Trudgian, *On consecutive primitive elements in a finite field*, *Bulletin of the London Mathematical Society* **47** (2015), 418–426. [arXiv:1410.6210v1](https://arxiv.org/abs/1410.6210v1), §2, pp. 2–3, for freeness and the counts; §3, pp. 4–5, for the single-position modification and Lemma 5, inequality (4) and its proof.
