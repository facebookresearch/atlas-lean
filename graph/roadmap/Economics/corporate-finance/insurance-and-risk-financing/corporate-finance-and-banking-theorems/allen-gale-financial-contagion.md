# Allen-Gale financial contagion in interbank networks

Interbank deposits let regional banks insure each other against liquidity shocks and attain the first best, but a small unexpected excess demand for liquidity can spread through an incomplete interbank network while a complete one absorbs it.

**Setting.** Four regions $A,B,C,D$ each have a bank and a continuum of depositors. In each state a fraction $\omega_H$ or $\omega_L$ of depositors in a region are early consumers, with $\omega_L<\omega_H$ and the aggregate fraction fixed at $\gamma=(\omega_H+\omega_L)/2$. The short asset returns $1$ per period; the long asset returns $R>1$ at date 2 or $r<1$ if liquidated at date 1. Interbank deposits form either the ring $A\to B\to C\to D\to A$ (incomplete) or the complete network.

**Theorem (Allen and Gale 2000).**

1. In the two regular states, the high-withdrawal regions are A and C or B and D. In the ring each bank places $\omega_H-\gamma$ deposit units with its successor; in the complete network each bank places $(\omega_H-\gamma)/2$ deposit units with each of the other three banks. With the first-best deposit contract these positions decentralize the first-best allocation in the regular states.
2. Add a zero-probability state in which one region's early-consumer fraction rises to $\gamma+\varepsilon$. There is an open set of parameters and shock sizes $\varepsilon>0$ for which, in the ring network, all four banks are forced into liquidation, while in the complete network with the same parameters at most the originating bank fails.

## Expansion

- Characterize the first best and show interbank withdrawals reallocate liquidity across regions with high and low shocks.
- In the perturbed state, compute each bank's buffer from liquidating the long asset at rate $r$ and the loss on its interbank claim on a failed neighbor.
- Show that in the ring the full loss passes to one neighbor and exceeds its buffer, while in the complete network the loss is split and absorbed.

## Depends on

None.

## Proof depends on

None.

## Sources

- [F. Allen, D. Gale, Financial Contagion, Journal of Political Economy 108 (2000) 1–33](https://doi.org/10.1086/262109)
