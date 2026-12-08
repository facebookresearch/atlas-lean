# Clock auctions are exactly the mechanisms preserving winners' privacy

A [DA clock auction](deferred-acceptance-clock-auctions-and-winners-privacy.md) with truthful bidding satisfies unconditional winners' privacy. Conversely, on a finite state space, any allocation rule implementable by an ex post incentive compatible communication protocol satisfying unconditional winners' privacy is implementable by a DA clock auction with truthful bidding.

## Proof sketch

A winner never exits, so its value does not affect the path. Conversely, ex post incentive compatibility makes the allocation rule monotonic; replace each message of the protocol by rounds that lower the sender's price until every type that could not win at that history has exited. Winners' privacy means no further information about potential winners is ever needed, so the clock auction reaches the same allocation.

## Depends on

- [Deferred-acceptance clock auctions and winners' privacy](deferred-acceptance-clock-auctions-and-winners-privacy.md)

## Proof depends on

- [Truthful bidding is obviously dominant in clock auctions](truthful-bidding-is-obviously-dominant-in-clock-auctions.md)

## Sources

- Paul Milgrom and Ilya Segal, "Clock Auctions and Radio Spectrum Reallocation", Journal of Political Economy 128(1) (2020), 1–31, doi:10.1086/704074, Section IV, Proposition 2 and its proof (pp. 14–15).
