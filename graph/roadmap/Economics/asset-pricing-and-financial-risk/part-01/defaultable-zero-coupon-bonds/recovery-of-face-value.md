# Defaultable zero-coupon bond with recovery of face value

Let $(\Omega, \mathcal{F}, P)$ be a probability space with a filtration $(\mathcal{F}_t)_{t \ge 0}$ satisfying the usual conditions, let $r$ be a predictable short-rate process, and let $Q$ be an equivalent martingale measure for $r$. A *contingent claim* $(Z, \sigma)$ pays an $\mathcal{F}_\sigma$-measurable amount $Z$ at a stopping time $\sigma$; its ex-dividend price at a time $t < \sigma$ is

$$
U_t = E^Q_t\Big[\exp\Big(-\int_t^\sigma r_u \, du\Big) Z\Big],
$$

where $E^Q_t$ is the expectation under $Q$ given $\mathcal{F}_t$, and the existence of this expectation is part of the assumption that $Q$ exists. A *defaultable claim* $((X, T), (X', \tau))$ consists of an underlying claim, the obligation to pay $X$ at the date $T$, and a default claim: the issuer defaults at the stopping time $\tau$ and the holder then receives $X'$. It generates the contingent claim paid at $\sigma = \min(T, \tau)$ of amount

$$
Z = X \mathbf{1}_{\{T < \tau\}} + X' \mathbf{1}_{\{\tau \le T\}},
$$

so a default at the maturity date itself, $\tau = T$, is settled by the default claim.

Under *recovery of face value*, a defaultable zero-coupon bond with face value $F$ and maturity $T$ is the defaultable claim with $X = F$ and $X' = (1 - L_\tau) F$, for a (possibly random) fractional loss process $L$: on $\{\tau \le T\}$ the holder receives the fraction $1 - L_\tau$ of the face value immediately at default, and on $\{\tau > T\}$ the face value at $T$. Its price at $t < \min(T, \tau)$ is

$$
U_t = E^Q_t\Big[\exp\Big(-\int_t^{\min(T, \tau)} r_u \, du\Big) \big(F \mathbf{1}_{\{\tau > T\}} + (1 - L_\tau) F \mathbf{1}_{\{\tau \le T\}}\big)\Big].
$$

The source takes the face value to be $1$; a general face value $F$ is this page's convention.

## Depends on

- None: stopping times, conditional expectations and the martingale measure are used in their standard probabilistic sense.

## Proof depends on

- The page states definitions only; nothing on it needs a proof.

## Sources

- D. Duffie and K. J. Singleton, "Modeling term structures of defaultable bonds", *The Review of Financial Studies* 12 (1999), 687–720; authors' copy, version of 4 February 1999: <https://web.stanford.edu/~duffie/ds.pdf>, Section 2.2 (contingent claims and their ex-dividend price (6), defaultable claims and the generated claim (7)) and Section 3.1 (the recovery-of-face-value formulation RFV).
