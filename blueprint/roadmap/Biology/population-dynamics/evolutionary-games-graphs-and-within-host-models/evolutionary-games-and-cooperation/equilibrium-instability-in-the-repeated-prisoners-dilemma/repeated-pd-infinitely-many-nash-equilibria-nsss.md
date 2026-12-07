# Repeated PD: infinitely many Nash equilibria, NSSs

This page asks how many strategies of the repeated prisoner's dilemma (PD), played for an uncertain and in expectation large number of rounds, are Nash equilibria or neutrally stable strategies, and how much cooperation those strategies sustain.

**Setting.** Two players repeat a prisoner's dilemma with actions $C$ (cooperate) and $D$ (defect). In one round, mutual cooperation pays each player $R$, mutual defection pays each $P$, a defector meeting a cooperator gets $T$, and that cooperator gets $L$ (written $S$ in the source), with $T > R > P > L$. After each round the game continues with probability $\delta \in (0,1)$, the continuation probability, so the expected number of rounds is $1/(1-\delta)$, and payoffs are discounted accordingly. A strategy $S$ maps histories to actions. $\pi(S', S) = (1-\delta)\sum_{t=1}^{\infty} \delta^{t-1} u_t(S', S)$ is the expected payoff of $S'$ against $S$, where $u_t(S', S)$ is the one-round payoff to $S'$ in round $t$ when $S'$ plays against $S$. With this normalization, $\pi(S, S)$ lies between $P$ (mutual defection) and $R$ (mutual cooperation), and its value measures the level of cooperation of $S$. In a large population playing $S$, a mutant $S'$ is

- *unable to invade* if $\pi(S', S) < \pi(S, S)$, or $\pi(S', S) = \pi(S, S)$ and $\pi(S', S') < \pi(S, S')$;
- a *neutral mutant* if $\pi(S', S) = \pi(S, S)$ and $\pi(S', S') = \pi(S, S')$.

$S$ is a Nash equilibrium if $\pi(S', S) \le \pi(S, S)$ for all $S'$, and *neutrally stable* (NSS) if every mutant either cannot invade or is neutral. Every NSS is a Nash equilibrium.

**Theorem.** In the repeated prisoner's dilemma with large enough continuation probability, there are infinitely many Nash equilibria and NSSs, with different levels of cooperation.

## Depends on

None.

## Proof depends on

None.

## Expansion

Evolution in an unrestricted strategy space therefore moves between equilibria, and long-run cooperation levels are set by the mutation (exploration) process rather than by any single stable strategy.

## Sources

- J. García and M. van Veelen, "No Strategy Can Win in the Repeated Prisoner's Dilemma: Linking Game Theory and Computer Simulations", *Frontiers in Robotics and AI* 5 (2018) 102, Section 2.2 (infinitely many Nash equilibria from the Folk theorem, Fudenberg and Maskin 1986; infinitely many NSSs, credited to Bendor and Swistak 1995) and Figure 1. <https://doi.org/10.3389/frobt.2018.00102> (PMC7805755)
