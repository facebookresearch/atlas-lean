# Deferred-acceptance clock auctions and winners' privacy

In a procurement setting with bidders $N$, each bidder $i$ has a type set $V_i \subseteq \mathbb R_+$, with state space $V = \prod_i V_i$, either wins (is paid $p_i$) or loses (is paid nothing), has preferences strictly increasing in the payment, and has a value $v_i \in V_i$, the payment making it indifferent between winning and losing. A *descending (deferred-acceptance, DA) clock auction* is a price mapping $p$ from histories $(A_1, \dots, A_t)$ of nested active sets, starting with $A_1 = N$, to price vectors, nonincreasing along histories and taking finitely many values. In period $t$ each active bidder whose price fell may exit or accept; if prices do not change the auction stops, and the active bidders win and are paid their last prices. Each bidder observes at least its own current price. The *truthful strategy* accepts exactly when $p_i \ge v_i$. A *communication protocol* implementing an allocation rule $a : V \to 2^N$ is an extensive game form whose terminal nodes map to winner sets, together with a map from values to strategies whose outcomes match $a$; it satisfies *unconditional winners' privacy* (UWP) if, whenever bidder $i$ wins at two values $v_i, v_i'$ against the same $v_{-i}$, the protocol ends at the same terminal node; it is *ex post incentive compatible* (EPIC) if its prescribed strategies are a Nash equilibrium even when every bidder observes the whole state.

## Depends on

None.

## Proof depends on

None.

## Sources

- Paul Milgrom and Ilya Segal, "Clock Auctions and Radio Spectrum Reallocation", Journal of Political Economy 128(1) (2020), 1–31, doi:10.1086/704074, Sections III–IV, Definitions 2–3 (pp. 11–14).
