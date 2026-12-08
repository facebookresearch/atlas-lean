# Clock auctions are deferred-acceptance threshold auctions

A *threshold auction* is a direct auction with a monotonic allocation rule (winning bidders still win at lower values) that pays each winner $i$ the threshold $\sup\{v_i' : i \in a(v_i', v_{-i})\}$; threshold auctions are strategy-proof. A *DA threshold auction* computes its allocation by the deferred-acceptance algorithm: with scores $s_i^A(v_i, v_{N \setminus A})$ nondecreasing in $v_i$, it starts from $A = N$ and repeatedly rejects the highest-scoring active bidders until all scores are zero. Then the direct mechanism of every finite [DA clock auction](deferred-acceptance-clock-auctions-and-winners-privacy.md) with truthful bidding, on a state space $V = \prod_i V_i$ with $V_i \subseteq \mathbb R_+$ containing every price the clock can offer bidder $i$ (for example $V = \mathbb R_+^N$), is a DA threshold auction, and on a finite state space every DA threshold auction is the direct mechanism of some finite DA clock auction with truthful bidding.

## Proof sketch

Score a bidder by the inverse of how long it would stay active under truthful bidding against the rejected bidders' values while the other active bidders never quit; the next bidders rejected by the algorithm are those who would exit the clock auction soonest, and final clock prices are threshold prices. Conversely, lower prices one minimal step at a time for the highest-scoring bidders at current prices.

## Depends on

- [Deferred-acceptance clock auctions and winners' privacy](deferred-acceptance-clock-auctions-and-winners-privacy.md)

## Proof depends on

- [Truthful bidding is obviously dominant in clock auctions](truthful-bidding-is-obviously-dominant-in-clock-auctions.md)

## Sources

- Paul Milgrom and Ilya Segal, "Clock Auctions and Radio Spectrum Reallocation", Journal of Political Economy 128(1) (2020), 1–31, doi:10.1086/704074, Section V, Definitions 4–5, Propositions 3–5 with proofs (pp. 15–18).
