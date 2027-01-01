# Share auction (uniform price)

A uniform-price share auction sells one perfectly divisible unit: each bidder submits a demand schedule, the price is the largest price at which aggregate demand covers the supply, and every bidder pays that single price for each share she receives.

**Setting.** There are $n\geq2$ bidders and one unit of a perfectly divisible good. A demand schedule is a continuous nonincreasing function $x_i:[0,\infty)\to[0,1]$ for which there is $\bar p_i<\infty$ with $x_i(p)=0$ for all $p\geq\bar p_i$. Aggregate demand is $D(p)=\sum_{i=1}^n x_i(p)$.

**Definition (uniform-price share auction).** If $D(0)\geq1$, the clearing price is

$$ p^*=\max\{p\geq0:D(p)\geq1\}, $$

which exists because this set is nonempty, closed and bounded; continuity of $D$ and maximality of $p^*$ give $D(p^*)=1$. Bidder $i$ receives the share $x_i(p^*)$ and pays $p^*x_i(p^*)$. If $D(0)<1$, then $p^*=0$, each bidder receives $x_i(0)$ at price $0$, and the remainder is unsold. When the whole unit has common value $v$ to every bidder, bidder $i$'s payoff is $(v-p^*)\,x_i(p^*)$.

**Remarks.**

- When supply clears fully, given the others' schedules, bidder $i$ effectively chooses a point $(p,S_i(p))$ on her residual supply curve $S_i(p)=1-\sum_{j\neq i}x_j(p)$.
- Uniform pricing distinguishes this format from the discriminatory share auction, in which each bidder pays her own marginal bid for every share she receives.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Wilson, Auctions of Shares, Quarterly Journal of Economics 93(4) (1979) 675-689: [doi:10.2307/1884475](https://doi.org/10.2307/1884475).
