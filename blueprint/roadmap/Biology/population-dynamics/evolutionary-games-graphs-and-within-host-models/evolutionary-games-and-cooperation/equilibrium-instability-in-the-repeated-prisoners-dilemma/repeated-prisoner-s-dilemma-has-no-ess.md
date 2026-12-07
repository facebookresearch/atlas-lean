# Repeated prisoner's dilemma has no ESS

This page asks whether any strategy of the repeated prisoner's dilemma, played for an uncertain and in expectation large number of rounds, is an evolutionarily stable strategy: a strategy that a large population can adopt so that no mutant arising in a small proportion can invade.

**Setting.** Two players repeat a prisoner's dilemma with actions $C$ (cooperate) and $D$ (defect). In one round, mutual cooperation pays each player $R$, mutual defection pays each $P$, a defector meeting a cooperator gets $T$, and that cooperator gets $L$ (written $S$ in the source), with $T > R > P > L$. After each round the game continues with probability $\delta \in (0,1)$, so the expected number of rounds is $1/(1-\delta)$, and payoffs are discounted accordingly. A strategy $S$ maps histories to actions. $\pi(S', S) = (1-\delta)\sum_{t=1}^{\infty} \delta^{t-1} u_t(S', S)$ is the expected payoff of $S'$ against $S$, where $u_t(S', S)$ is the one-round payoff to $S'$ in round $t$ when $S'$ plays against $S$. In a large population playing $S$, a mutant $S'$ is *unable to invade* if $\pi(S', S) < \pi(S, S)$, or $\pi(S', S) = \pi(S, S)$ and $\pi(S', S') < \pi(S, S')$. $S$ is an *evolutionarily stable strategy* (ESS) if no mutant can invade.

**Theorem.** In the repeated prisoner's dilemma with sufficiently many expected repetitions, no strategy is an ESS.

## Depends on

- [Evolutionarily stable state of a matrix game](../../../stability-of-evolutionarily-stable-states/is-ess.md)

## Proof depends on

None.

## Expansion

Against any strategy, a mutant that differs only off the equilibrium path (in histories never reached when the resident plays itself) is neutral.

## Sources

- J. García and M. van Veelen, "No Strategy Can Win in the Repeated Prisoner's Dilemma: Linking Game Theory and Computer Simulations", *Frontiers in Robotics and AI* 5 (2018) 102, Section 2.2 (no strategy is ESS, credited to Selten and Hammerstein 1984) and Figure 1. <https://doi.org/10.3389/frobt.2018.00102> (PMC7805755)
