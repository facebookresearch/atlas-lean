# Average number of stable matchings

For a random stable marriage instance with $n$ men and $n$ women whose preferences are independent uniformly random rankings, the expected number of stable matchings grows like $e^{-1}n\ln n$.

**Setting.** There are $n$ men and $n$ women. Each agent's preference is a complete strict ranking of all agents on the other side, all $2n$ rankings drawn independently and uniformly at random, and every partner is acceptable. Let $S_n$ be the number of stable matchings of the random instance.

**Theorem (Pittel 1989).** As $n\to\infty$,

$$ \mathbb E[S_n]=\big(e^{-1}+o(1)\big)\,n\ln n. $$

## Expansion

- Write $\mathbb E[S_n]=n!\,\Pr(\mu\text{ is stable})$ for a fixed perfect matching $\mu$ by symmetry.
- Express $\Pr(\mu\text{ is stable})$ as an $n$-fold integral via Knuth's representation, attaching independent uniform random variables to the ranks of partners.
- Evaluate the integral asymptotically by Laplace-type analysis around the dominant region, obtaining $e^{-1}n\ln n$ after multiplying by $n!$.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Pittel, The Average Number of Stable Matchings, SIAM Journal on Discrete Mathematics 2(4) (1989) 530-549: [doi:10.1137/0402048](https://doi.org/10.1137/0402048).
