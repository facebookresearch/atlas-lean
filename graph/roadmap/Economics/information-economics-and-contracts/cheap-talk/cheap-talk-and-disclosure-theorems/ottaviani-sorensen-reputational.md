# Ottaviani–Sørensen reputational cheap talk

An expert who cares only about being perceived as well informed cannot truthfully report a rich private signal; in the normal learning model only binary information is credibly conveyed.

**Setting.** A state $x$ is realized; an expert of unknown ability $t$ (unknown also to the expert) observes a signal $s$ whose informativeness about $x$ increases with $t$, and sends a costless message $m$. An evaluator later observes $x$ and forms the reputation $\mathbb E[t\mid m,x]$; the expert's payoff is a strictly increasing function of this reputation.

**Theorem (Ottaviani and Sørensen 2006).**

- In general there is no equilibrium in which the expert truthfully reveals a continuously distributed signal.
- In the normal learning model, where $x$ and $s$ are jointly normal given ability with signal precision increasing in $t$, every informative equilibrium partitions signals into at most two messages, so the expert conveys at most the direction of the signal relative to the prior mean.

## Expansion

- Write the expert's expected reputation from message $m$ given signal $s$ as an integral over $x$ against the posterior given $s$.
- Show that truthful reporting would require the induced reputation to be maximized at the true signal for all $s$, which fails since extreme claims are rewarded when confirmed.
- In the normal model use symmetry and monotonicity of the reputation function to rule out three or more messages.

## Depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Proof depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Sources

- [Ottaviani, M. and Sørensen, P. N. (2006). Reputational cheap talk. The RAND Journal of Economics 37, 155–175](https://doi.org/10.1111/j.1756-2171.2006.tb00010.x)
