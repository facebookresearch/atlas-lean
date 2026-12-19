# Strict interlacing of the first two normalized entries

Let $q\in\mathbb R$ satisfy $0<q\le1$. For every $n\ge2$, the first polynomial $p_{n,1}$ of the normalized row strictly interlaces the second polynomial $p_{n,2}$. Both polynomials have only real roots. In decreasing order with multiplicities, let their root lists be $r_1,\ldots,r_d$ and $s_1,\ldots,s_e$, respectively. The strict order means $d\le e\le d+1$, $s_k>r_k$ for $1\le k\le d$, and $r_k>s_{k+1}$ whenever $1\le k\le d$ and $k+1\le e$.

## Depends on

- [Normalized first-letter polynomials for a fixed shift](normalized-first-letter-recurrence.md)
- [Real-rooted polynomials](../is-real-rooted.md)
- [Testing interlacing by two compatible pairs](../../interlacing-families-of-polynomials/testing-interlacing-by-two-compatible-pairs.md) for the directed weak root order, including equal degrees; the compatibility criterion is not assumed.

## Proof depends on

- [Weak interlacing within each normalized row](interlacing-of-the-normalized-rows.md)
- [Well-founded induction](../../../../Order/ordered-sets/well-founded-induction.md)
- Lemma 4.1: multiplication by $t$ to reverse weak interlacing, positive rescaling, and preservation of a strict pair under addition on either side of a weakly interlacing summand.

## Expansion

Check the size-two pair $t+q,t$ in the stated order. In the induction step isolate the strict term in the sum for $p_{n+1,2}$, then use the positive scalar $q$ when comparing this sum with $p_{n+1,1}$.

## Sources

- Petter Brändén and Katharina Jochemko, [*The Eulerian transformation*](https://arxiv.org/pdf/2103.00890v2), §4, Lemma 4.1, p. 7, and the induction on the first two entries in the proof of Theorem 4.4, pp. 9–10. The [arXiv listing](https://arxiv.org/abs/2103.00890v2) states the paper was accepted to *Transactions of the American Mathematical Society* (arXiv:2103.00890v2, listing read 19 December 2026).
