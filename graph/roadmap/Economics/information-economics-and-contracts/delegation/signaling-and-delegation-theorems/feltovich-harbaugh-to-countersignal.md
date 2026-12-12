# Feltovich–Harbaugh–To countersignaling

When the receiver also sees noisy exogenous information about the sender's type, medium types may signal while high types countersignal by not signaling, so equilibrium signaling is non-monotone in type.

**Setting.** Sender types $t\in\{L,M,H\}$, $L<M<H$, each with positive prior probability. The receiver observes an exogenous signal $x\in\{x_\ell,x_h\}$ with $\Pr(x_h\mid t)$ strictly increasing in $t$, and the sender's costly signal $s\in\{0,1\}$ at cost $k_t>0$, strictly decreasing in $t$. The receiver pays the sender the expected value of $t$ given $(s,x)$, and the sender maximizes expected payment minus signaling cost.

**Theorem (Feltovich, Harbaugh and To 2002).** There is a nonempty open set of parameters, those in which $x$ separates $H$ from $L$ well but separates $M$ from $H$ poorly, for which a perfect Bayesian equilibrium exists in which $M$ sends $s=1$ while $L$ and $H$ send $s=0$. In it the sender's signal is non-monotone in type, and $H$ is distinguished from $L$ among non-signalers through $x$.

## Expansion

- Compute expected payments for each type under the candidate strategy using Bayes' rule given $(s,x)$.
- $H$ forgoes signaling because the exogenous signal already separates it from $L$ and the cost exceeds the gain.
- $M$ signals because pooling with $L$ among non-signalers is costly given weak separation of $M$ from $L$ by $x$; verify $L$ does not mimic.

## Depends on

- [Monotone signaling game](monotone-signaling-game.md)

## Proof depends on

None.

## Sources

- [Feltovich, Harbaugh and To (2002), Too Cool for School? Signalling and Countersignalling, RAND Journal of Economics 33, 630–649](https://doi.org/10.2307/3087478)
