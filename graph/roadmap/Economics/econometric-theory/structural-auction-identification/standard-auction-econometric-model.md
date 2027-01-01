# Standard auction econometric model

**Bidders, values and signals.** A single indivisible object is sold to one of $n \ge 2$ risk-neutral bidders, where $n$ is known to the bidders and to the econometrician. Bidder $i$ receives a private signal $X_i$ and has value $V_i$ for the object. In a **private values** model $V_i = X_i$; in a **common values** model $V_i$ depends on other bidders' signals or on a common unknown component. The **independent private values** (IPV) model assumes that $V_1, \dots, V_n$ are independent; the **symmetric IPV** model assumes they are independent and identically distributed with distribution function $F_V$ that has a continuous positive density $f_V$ on its support $[\underline{v}, \overline{v}]$. In the **affiliated private values** model, the joint density of values is affiliated (log-supermodular). Write $V_{(k:n)}$ for the $k$-th smallest of $V_1, \dots, V_n$, so that $V_{(n:n)}$ is the highest value and $V_{(n-1:n)}$ the second-highest.

**Auction formats.** In a **first-price sealed-bid auction** the highest bidder wins and pays her bid. In a **second-price sealed-bid auction** the highest bidder wins and pays the second-highest bid. In an **ascending (English button) auction** the price rises continuously, bidders drop out irreversibly, and the last remaining bidder wins at the price at which the second-to-last bidder drops out. The **transaction price** is the price the winner pays.

**Equilibrium.** Observed play is a Bayesian Nash equilibrium of the auction game in which each bidder knows her own signal, the number of bidders and the joint distribution of signals and values. In the symmetric IPV model a **bidding strategy** in a sealed-bid auction is a function $\beta : [\underline{v}, \overline{v}] \to \mathbb{R}$ from values to bids, and a **symmetric equilibrium** is an equilibrium in which all bidders use the same strategy.

**Observables and identification.** The econometrician observes, across independent auctions with the same $n$, some functions of equilibrium play: all bids, the winning bid, the transaction price, or the identity of the winner. A primitive such as $F_V$ is **nonparametrically identified** from a given set of observables if any two primitives in the model class that generate the same distribution of observables are equal.

## Depends on

None.

## Sources

- Susan Athey and Philip A. Haile, "Identification of Standard Auction Models", *Econometrica* 70(6):2107–2140, 2002, [doi:10.1111/1468-0262.00371](https://doi.org/10.1111/1468-0262.00371).
