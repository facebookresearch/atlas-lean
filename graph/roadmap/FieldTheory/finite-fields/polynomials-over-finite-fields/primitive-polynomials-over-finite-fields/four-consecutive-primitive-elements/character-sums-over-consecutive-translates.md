# Character sums over consecutive translates

Let $\mathbb F_q$ have characteristic $p$, and let $n$ be an integer with $3\le n\le p$. For $1\le j\le n$, take a multiplicative character $\chi_j:\mathbb F_q^\times\to\mathbb C^\times$ whose order $d_j$ is a squarefree divisor of $q-1$. Use $\chi_j(0)=0$ even for the trivial character. Put

$$
S=\sum_{a\in\mathbb F_q}\prod_{j=1}^n\chi_j(a+j-1),
$$

where the shifts are multiples of the field unit. If every $d_j=1$, then $S=q-n$. If at least one $d_j>1$, then

$$
|S|\le (n-1)\sqrt q.
$$

## Depends on

- [Finite fields](../../../finite-field-existence.md) supply the domain of the sum.
- Each $\chi_j$ is a [multiplicative character extended by zero](../../../../../NumberTheory/exponential-sums/multiplicative-characters-extended-by-zero/the-multiplicative-character-structure-on-a-mono.md), even when it is trivial.
- [Order of an element](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) here refers to the character group under pointwise multiplication on $\mathbb F_q^\times$.
- A [squarefree](../../../../../Algebra/divisibility-and-gcd/squarefree-elements/statement.md) divisor has no repeated [prime](../../../../../NumberTheory/primes-primality/prime-number.md) factor.

## Proof depends on

- [Cyclicity of the multiplicative group](../../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md) underlies the use of one character for all the factors.
- In the proof of Lemma 2, Cohen, Oliveira e Silva and Trudgian use the Weil bound for a multiplicative character evaluated on a polynomial with the $n$ distinct shifts as linear factors.

## Expansion

Separate the count for trivial characters from the reduction to one character of order $\operatorname{lcm}(d_1,\ldots,d_n)$. The latter case needs the polynomial character-sum bound and verification of its hypotheses for the product in the proof of Lemma 2.

## Sources

- Stephen D. Cohen, Tomás Oliveira e Silva and Tim Trudgian, *On consecutive primitive elements in a finite field*, *Bulletin of the London Mathematical Society* **47** (2015), 418–426. [arXiv:1410.6210v1](https://arxiv.org/abs/1410.6210v1), §2, pp. 2–3: extension at zero, the definition of $S$ in Lemma 1, and Lemma 2 with its proof.
