# Repeated prisoner's dilemma has no RAII strategy

This page asks whether any strategy of the repeated prisoner's dilemma, played for an uncertain and in expectation large number of rounds, is robust against indirect invasions. Such an invasion is a chain of neutral mutants that drifts into the population and then lets in a strategy that could not invade on its own.

**Setting.** Two players repeat a prisoner's dilemma with actions $C$ (cooperate) and $D$ (defect). In one round, mutual cooperation pays each player $R$, mutual defection pays each $P$, a defector meeting a cooperator gets $T$, and that cooperator gets $L$ (written $S$ in the source), with $T > R > P > L$. After each round the game continues with probability $\delta \in (0,1)$, so the expected number of rounds is $1/(1-\delta)$, and payoffs are discounted accordingly. A strategy $S$ maps histories to actions. $\pi(S', S) = (1-\delta)\sum_{t=1}^{\infty} \delta^{t-1} u_t(S', S)$ is the expected payoff of $S'$ against $S$, where $u_t(S', S)$ is the one-round payoff to $S'$ in round $t$ when $S'$ plays against $S$. In a large population playing $S$, a mutant $S'$ is

- *unable to invade* if $\pi(S', S) < \pi(S, S)$, or $\pi(S', S) = \pi(S, S)$ and $\pi(S', S') < \pi(S, S')$;
- a *neutral mutant* if $\pi(S', S) = \pi(S, S)$ and $\pi(S', S') = \pi(S, S')$.

$S$ is a Nash equilibrium if $\pi(S', S) \le \pi(S, S)$ for all $S'$; *neutrally stable* (NSS) if every mutant either cannot invade or is neutral; and *robust against indirect invasions* (RAII) if it is an NSS and no chain of neutral mutants opens the door to a strategy that can then invade.

**Theorem.** In the repeated prisoner's dilemma with sufficiently many expected repetitions, no strategy is RAII: from every Nash equilibrium there is a path out, a sequence of neutral mutants after which a strategy that could not invade the original population can invade.

**Example.** Tit-for-tat (TFT) is a Nash equilibrium for $\delta$ large enough but not an ESS: always-cooperate (ALLC) earns exactly what TFT earns against TFT and against ALLC, so it drifts in neutrally. Once ALLC is sufficiently frequent, always-defect (ALLD), which cannot invade pure TFT, invades by exploiting ALLC.

## Depends on

None.

## Proof depends on

None.

## Expansion

Against any strategy, a mutant that differs only off the equilibrium path (in histories never reached when the resident plays itself) is neutral. Such drift can remove the punishment that kept a defector out, which is the indirect invasion; conversely, defecting populations can be indirectly invaded by cooperative strategies. Evolution in an unrestricted strategy space therefore moves between equilibria, and long-run cooperation levels are set by the mutation (exploration) process rather than by any single stable strategy.

## Sources

- J. García and M. van Veelen, "No Strategy Can Win in the Repeated Prisoner's Dilemma: Linking Game Theory and Computer Simulations", *Frontiers in Robotics and AI* 5 (2018) 102, Section 2.2 (no strategy is RAII, credited to García and van Veelen 2016) and Figure 1. <https://doi.org/10.3389/frobt.2018.00102> (PMC7805755)
