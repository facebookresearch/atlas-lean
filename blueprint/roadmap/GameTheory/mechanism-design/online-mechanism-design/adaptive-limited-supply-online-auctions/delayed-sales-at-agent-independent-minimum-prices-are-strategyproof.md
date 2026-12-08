# Delayed sales at agent-independent minimum prices are strategyproof

In an [online auction](online-auctions-with-arrivals-departures-and-random-ordering.md), suppose that for each agent $i$ the auction constructs a price schedule $p_i(t)$, possibly randomized but independent of $i$'s own report. Let $p_{\min, i} = \min_{\hat a_i \le t \le \hat d_i} p_i(t)$, first attained at period $m_i$. If the auction allocates an item to $i$ whenever $p_{\min, i} < \hat v_i$, at price $p_{\min, i}$ and in some period $t$ with $m_i \le t \le \hat d_i$, and never allocates to $i$ when $p_{\min, i} > \hat v_i$, then it is strategyproof.

## Proof sketch

With a sale at the period of the minimum price, the report decides only whether the agent buys, not the price, so truthful reporting is dominant. Delaying the sale to any period in $[m_i, \hat d_i]$ is optimal against the perturbed schedule equal to $p_i(t)$ before $m_i$ and to $p_{\min, i}$ afterwards, which is independent of the reported value; a later reported arrival or an earlier reported departure can only raise the minimum, and a later reported departure can lower it only after the true departure.

## Depends on

- [Online auctions with arrivals, departures and random ordering](online-auctions-with-arrivals-departures-and-random-ordering.md)

## Proof depends on

None.

## Sources

- Mohammad T. Hajiaghayi, Robert Kleinberg and David C. Parkes, "Adaptive Limited-Supply Online Auctions", Proceedings of the 5th ACM Conference on Electronic Commerce (EC 2004), 71–80, doi:10.1145/988772.988784, Section 4, Lemma 2 and its proof (p. 73).
