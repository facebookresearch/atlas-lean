# Defaultable zero-coupon bond with recovery of treasury

Take the setting of [recovery of face value](recovery-of-face-value.md): a filtration satisfying the usual conditions, a predictable short-rate process $r$, an equivalent martingale measure $Q$ for $r$, contingent claims $(Z, \sigma)$ with ex-dividend price $U_t = E^Q_t[\exp(-\int_t^\sigma r_u \, du) Z]$ for $t < \sigma$, and defaultable claims $((X, T), (X', \tau))$, which pay $X$ at $T$ on $\{T < \tau\}$ and $X'$ at the default time $\tau$ on $\{\tau \le T\}$.

Let $P_t$ be the price at time $t$ of the otherwise-equivalent default-free zero-coupon bond, the contingent claim paying the face value $F$ at $T$:

$$
P_t = E^Q_t\Big[\exp\Big(-\int_t^T r_u \, du\Big) F\Big], \qquad t < T,
$$

and $P_T = F$. Under *recovery of treasury*, a defaultable zero-coupon bond with face value $F$ and maturity $T$ is the defaultable claim with $X = F$ and $X' = (1 - L_\tau) P_\tau$, for an exogenously specified fractional process $L$: on $\{\tau \le T\}$ the holder receives at default the fraction $1 - L_\tau$ of the price of the default-free bond, and on $\{\tau > T\}$ the face value at $T$. Its price at $t < \min(T, \tau)$ is

$$
U_t = E^Q_t\Big[\exp\Big(-\int_t^{\min(T, \tau)} r_u \, du\Big) \big(F \mathbf{1}_{\{\tau > T\}} + (1 - L_\tau) P_\tau \mathbf{1}_{\{\tau \le T\}}\big)\Big].
$$

The source takes the face value to be $1$; a general face value $F$ is this page's convention.

## Remarks

The source's claims beyond the statement above. For zero-coupon bonds, recovery of treasury can be read as the holder receiving the fraction $1 - L$ of par at the maturity date of the bond instead of at default; with a constant $L$, the payoff at maturity in the event of default is then $1 - L$ whatever the default time (Duffie and Singleton, Section 3.1 and its footnote 19). Bielecki, Jeanblanc and Rutkowski model a defaultable zero-coupon bond with fractional recovery of Treasury value by the terminal payoff $N \mathbf{1}_{\{\tau > T\}} + \delta N \mathbf{1}_{\{\tau \le T\}}$ at $T$, with notional $N > 0$ (the source writes $L$ for it) and constant recovery rate $\delta \in [0, 1)$ (Section 2.2.3). They also state that a credit default swap whose payment at default is $1 - \delta B(\tau, T)$, with $B(t, T)$ the price of the default-free zero-coupon bond paying $1$ at $T$, corresponds to the fractional recovery of Treasury value scheme for a defaultable bond of the reference entity (Section 1.5.2).

## Depends on

- [Defaultable zero-coupon bond with recovery of face value](recovery-of-face-value.md): the contingent claims, their ex-dividend price and the defaultable claims this page specializes.

## Proof depends on

- The page states definitions only; nothing on it needs a proof.

## Sources

- D. Duffie and K. J. Singleton, "Modeling term structures of defaultable bonds", *The Review of Financial Studies* 12 (1999), 687–720; authors' copy, version of 4 February 1999: <https://web.stanford.edu/~duffie/ds.pdf>, Section 2.2 ((6) and (7)) and Section 3.1 (the recovery-of-treasury formulation RT and footnote 19).
- T. R. Bielecki, M. Jeanblanc and M. Rutkowski, "Hedging of defaultable claims", lecture notes, *Paris-Princeton Lectures on Mathematical Finance 2004*, version of 15 May 2004, <http://math.iit.edu/~bielecki/publication/HEDGING_BJR_2004.pdf>: Section 1.5.2 (paragraph "Credit Default Swaps") and Section 2.2.3 (paragraph "Defaultable Bond").
