# Knowledge bound for one matching relation from a bounded-length message

Fix integers $n \ge 2$ and $r \ge 2$, and a real number $f \ge 0$. Let $\mathcal{M}_{n,r}$ denote the finite space of $r$-dimensional matching relations on $[n]$, which has cardinality $(n!)^{r-1}$, and let $S$ be drawn uniformly at random from $\mathcal{M}_{n,r}$ (so its Shannon entropy in bits is $H(S) = (r - 1)\log_2(n!) > 0$). Let $m \colon \mathcal{M}_{n,r} \to \mathcal{A}$ be a deterministic message function into a finite message alphabet $\mathcal{A}$ satisfying $\log_2 |\mathcal{A}| \le f \cdot (r - 1)\log_2(n!)$ (for example, fixed-length bit strings of length at most $f \cdot (r - 1)\log_2(n!)$ bits). For each message $v$ in the image of $m$, define the set of tuples known from $v$ by

$$
K_v = \bigl\{t \in [n]^r \mid \forall S' \in \mathcal{M}_{n,r},\; m(S') = v \implies t \in S'\bigr\}.
$$

Then the expected number of tuples known from $m(S)$ satisfies

$$
\mathbb{E}\bigl[|K_{m(S)}|\bigr] \le f \cdot n.
$$

## Depends on

- [Space of matching relations](../matching-relation.md)

## Proof depends on

- [Counting matching relations](../card-matching-relation.md)
- [Chain rule for entropy](../../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/shannon-entropy-eq-add-finite-conditiona.md)
- [Entropy is at most the logarithm of the alphabet size](../../../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-le-logb-card.md)
- [Only the uniform law attains the maximal entropy](../../../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-eq-logb-card-iff.md)

## Sources

- P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*, Proc. 32nd ACM PODS (2013), pp. 273–284, [authors' copy, §3.2.1, Lemma 3.7, p. 7](https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf#page=7).
- P. Koutris, *Query Processing for Massively Parallel Systems*, Ph.D. dissertation, University of Washington (2015), [§4.2.1, Lemma 4.2.5 and Proposition 4.2.6, pp. 40–42](https://pages.cs.wisc.edu/~paris/papers/thesis.pdf#page=50) (case $m_j = n$).
