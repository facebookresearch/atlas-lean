# Deferred-acceptance prices are competitive

Let $a$ be the allocation rule of a [DA threshold auction](clock-auctions-are-deferred-acceptance-threshold-auctions.md), $v$ a value profile, $A \subseteq N$ and $p_A$ prices for $A$. Call $(A, p)$ an *$a$-competitive equilibrium* in state $v$ if $v_i \le p_i$ for $i \in A$, $v_i \ge p_i$ for $i \notin A$, and $A = a(p)$. The following are equivalent:

1. $A = a(v)$ and, for each $i \in A$, $p_i$ equals $i$'s threshold price $\sup\{v_i' : i \in a(v_i', v_{-i})\}$;
2. $(p_A, v_{N \setminus A})$ is a maximal price vector such that $(A, p_A, v_{N \setminus A})$ is an $a$-competitive equilibrium in state $v$;
3. the bid profile $(p_A, v_{N \setminus A})$ is a full-information Nash equilibrium in state $v$ of the paid-as-bid auction with allocation rule $a$, yielding allocation $A$.

## Proof sketch

Maximal competitive prices must equal threshold prices, using winners' privacy for the allocation at those prices; threshold bids are then paid-as-bid equilibria, since raising a winning bid loses and monotonicity blocks losers. Conversely, at a paid-as-bid equilibrium losers bid their values and winners' best responses make the prices a maximal competitive equilibrium.

## Depends on

- [Clock auctions are deferred-acceptance threshold auctions](clock-auctions-are-deferred-acceptance-threshold-auctions.md)
- [Deferred-acceptance clock auctions and winners' privacy](deferred-acceptance-clock-auctions-and-winners-privacy.md)

## Proof depends on

- [Clock auctions are exactly the mechanisms preserving winners' privacy](clock-auctions-are-exactly-the-mechanisms-preserving-winners-privacy.md)

## Sources

- Paul Milgrom and Ilya Segal, "Clock Auctions and Radio Spectrum Reallocation", Journal of Political Economy 128(1) (2020), 1–31, doi:10.1086/704074, Section VIII, Definition 6, Proposition 7 and its proof (pp. 23–24).
