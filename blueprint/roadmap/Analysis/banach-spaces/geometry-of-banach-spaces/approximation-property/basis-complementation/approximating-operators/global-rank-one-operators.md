# The global rank-one operator list

Take finite-range envelopes $N_n$ for adjacent approximants $U_n$, and positive tolerances $\epsilon_n$ decreasing to zero. Choose on $N_n$ a positive finite list $(B_s^n)_{s=1}^{p_n}$ of rank-at-most-one maps summing to identity, whose heads $H_s^n=\sum_{t\le s}B_t^n$ and tails $Q_s^n=\sum_{t>s}B_t^n$ satisfy $\|H_s^n\|+\|Q_s^n\|\le1+\epsilon_n$. Use a single zero map when $N_n=0$. At $k=q_{n-1}+s$, define $A_k=i_nB_s^n(\widetilde U_n-\widetilde U_{n-1})$. Each $A_k:E\to E$ has rank at most one.

## Construction

The two corestricted maps have the common domain and codomain required for subtraction and composition. A rank-one splitting map may give a zero composition, so no exact rank-one assertion is used.

## Depends on

- [Finite range envelopes for adjacent approximants](finite-range-envelopes.md)
- [Indexing positive finite blocks](positive-block-indexing.md)

## Proof depends on

- [A finite identity splitting with controlled head and tail](../finite-rank-splitting/near-bicontractive-finite-rank-splitting.md)

## Sources

- J. Mujica and D. M. Vieira, Schauder bases and the bounded approximation property in separable Banach spaces, Studia Mathematica 196(1) (2010), 1–12 — [source edition](https://doi.org/10.4064/sm196-1-1), Theorem 1.2 construction, printed p. 4, with range and zero-rank repairs.
