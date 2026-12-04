# No online single-item auction is better than 2-competitive for efficiency

For every $\varepsilon > 0$ there is no online single-item auction mechanism, strategyproof or not, that is $(2 - \varepsilon)$-competitive for efficiency in the [random ordering model](online-auctions-with-arrivals-departures-and-random-ordering.md).

## Proof sketch

Replace each integer $x$ of the [consecutive-integer bid sets](no-stopping-rule-picks-the-maximum-of-consecutive-integers-with-probability-above-one-half.md) by the bid $(10/\varepsilon)^{x}$, so that every bid other than the highest is at most $\varepsilon/10$ times the highest, and give the agents disjoint intervals, so that the mechanism acts as an online stopping rule. It allocates to the highest bidder with probability below $1/2 + \varepsilon/10$, so its expected efficiency is below $(1/2 + \varepsilon/5)\, v^{(1)}$ on some bid set.

## Depends on

- [Online auctions with arrivals, departures and random ordering](online-auctions-with-arrivals-departures-and-random-ordering.md)

## Proof depends on

- [No stopping rule picks the maximum of consecutive integers with probability above one half](no-stopping-rule-picks-the-maximum-of-consecutive-integers-with-probability-above-one-half.md)

## Sources

- Mohammad T. Hajiaghayi, Robert Kleinberg and David C. Parkes, "Adaptive Limited-Supply Online Auctions", Proceedings of the 5th ACM Conference on Electronic Commerce (EC 2004), 71–80, doi:10.1145/988772.988784, Section 5.2, Theorem 9 and its proof (pp. 75–76).
