# Monotone signaling game

A sender with an ordered private type chooses a costly signal, a receiver responds after updating beliefs, sender payoffs satisfy single crossing, and the receiver's best response rises with beliefs about the type.

**Setting.** The type set $T\subseteq\mathbb{R}$ is either finite, $t_1<\dots<t_n$, or an interval $[\underline{t},\overline{t}]$, with a full-support prior $\pi$. Signals lie in $S\subseteq\mathbb{R}$ and responses in $R\subseteq\mathbb{R}$. The sender's payoff is $U(t,s,r)$ and the receiver's is $V(t,s,r)$.

**Definition (monotone signaling game).** The game is monotone if:

- $U$ is strictly increasing in $r$;
- single crossing: for $t'>t$, $s'>s$ and any $r,r'$, if $U(t,s',r')\ge U(t,s,r)$ then $U(t',s',r')>U(t',s,r)$;
- for each signal $s$ and belief $\mu\in\Delta(T)$ the receiver has a unique best response $\rho(s,\mu)$, nondecreasing in $\mu$ in the first-order stochastic dominance order.

A perfect Bayesian equilibrium consists of a sender strategy $\sigma:T\to\Delta(S)$, a receiver response $r(s)=\rho(s,\mu(\cdot\mid s))$, and beliefs $\mu(\cdot\mid s)$. For every type $t$, $\sigma(\cdot\mid t)$ assigns probability one to signals maximizing $U(t,s,r(s))$. The beliefs are a regular conditional distribution of the type given the signal under the prior and sender strategy, specified up to induced-signal null sets; off-path beliefs must still make the receiver's response optimal. It is separating if distinct types send distinct signals and pooling if all types send one signal.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Mailath (1987), Incentive Compatibility in Signaling Games with a Continuum of Types, Econometrica 55](https://doi.org/10.2307/1913560)
- [Banks and Sobel (1987), Equilibrium Selection in Signaling Games, Econometrica 55](https://doi.org/10.2307/1913604)
