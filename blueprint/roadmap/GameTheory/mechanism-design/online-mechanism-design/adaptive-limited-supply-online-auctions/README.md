# Adaptive limited-supply online auctions

Agents with private values arrive and depart over time, and the seller of a single item knows only how many will come. Running a Vickrey auction among the first half of the arrivals and then posting the highest early bid as a reserve gives a strategyproof online auction whose expected efficiency and revenue are within a factor about four of the offline Vickrey auction when values are matched to arrival times at random; a sample of about $n/e$ arrivals improves the efficiency factor to about $e$, and no online mechanism does better than a factor two.

## Idea

Each agent faces a price schedule set by the other agents' bids, so truthful reporting of value and timing is dominant, as in a posted-price mechanism with delayed sales. The competitive analysis is that of the secretary problem: with random ordering, the sample reveals a good reserve with constant probability.

## Statements

- [The half-sample secretary auction is four-competitive](the-half-sample-secretary-auction-is-four-competitive.md)
- [Online auctions with arrivals, departures and random ordering](online-auctions-with-arrivals-departures-and-random-ordering.md)
- [Delayed sales at agent-independent minimum prices are strategyproof](delayed-sales-at-agent-independent-minimum-prices-are-strategyproof.md)
- [The two-phase secretary auction](the-two-phase-secretary-auction.md)
- [The two-phase secretary auction is strategyproof](the-two-phase-secretary-auction-is-strategyproof.md)
- [A strongly strategyproof four-competitive online auction](a-strongly-strategyproof-four-competitive-online-auction.md)
- [The 1/e-sample secretary auction is e-competitive for efficiency](the-1-over-e-sample-secretary-auction-is-e-competitive-for-efficiency.md)
- [No stopping rule picks the maximum of consecutive integers with probability above one half](no-stopping-rule-picks-the-maximum-of-consecutive-integers-with-probability-above-one-half.md)
- [No online single-item auction is better than 2-competitive for efficiency](no-online-single-item-auction-is-better-than-2-competitive-for-efficiency.md)

## Sources

- Mohammad T. Hajiaghayi, Robert Kleinberg and David C. Parkes, "Adaptive Limited-Supply Online Auctions", Proceedings of the 5th ACM Conference on Electronic Commerce (EC 2004), 71–80, doi:10.1145/988772.988784, Sections 2–5.2.
