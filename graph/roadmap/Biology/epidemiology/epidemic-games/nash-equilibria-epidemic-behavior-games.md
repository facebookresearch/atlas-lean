# Uniqueness and structure of equilibria in coupled epidemic-behavior differential games

For Reluga's social-distancing differential game on an SIR epidemic wave, it is open whether the equilibrium strategies computed from the necessary conditions are the unique subgame perfect equilibria, as Reluga conjectured.

**Epidemic.** In Reluga's dimensionless variables (time in disease generations, population sizes relative to the critical population size), the susceptible and infected fractions evolve under the population strategy $\bar c(t)\ge 0$ by

$$\dot S=-s(\bar c)\,IS,\qquad \dot I=s(\bar c)\,IS-I,\qquad S(0)=R_0-I_0,\quad I(0)=I_0,$$

with $R_0>1$ and $0<I_0<R_0$. Here $s:[0,\infty)\to(0,1]$ is the relative infection risk at social-distancing investment $c$, differentiable, decreasing and strictly convex with $s(0)=1$; Reluga's computations use $s(c)=1/(1+mc)$ with $m>0$.

**Game.** A susceptible individual who invests $c(t)\ge 0$ per unit time pays that cost while susceptible, is infected at rate $s(c(t))I(t)$, and then pays an infection cost normalized to $1$ (value $V_I=-1$). There is no discounting. In the finite-horizon game all remaining susceptibles are vaccinated at a known time $t_f\in(0,\infty)$ at no cost, so the value of being susceptible satisfies $V_S(t_f)=0$; in the infinite-horizon game no vaccine arrives. A strategy $c^*$ (in feedback form) is a Nash equilibrium if no individual can raise its expected value $V_S(0;c,c^*)$ by deviating from $c^*$ while the population plays $c^*$, and a subgame perfect equilibrium if this holds from every reachable state.

**Question.** For every admissible $s$, $R_0$, $I_0$ and every $t_f\in(0,\infty]$, is there exactly one subgame perfect equilibrium of this game, namely the one determined by Reluga's equilibrium conditions?

## What would settle it

A proof of existence and uniqueness of the subgame perfect equilibrium for the stated class, or admissible parameters with two distinct subgame perfect equilibria (or none).

## Status

Status (as of 2026-12-12): Open problem as posed by Reluga (2010, section "The Social Distancing Game"). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Reluga writes that he "will not address the problem of ruling out finite-time blowup of the Hamilton–Jacobi equation and establishing existence and uniqueness of subgame perfect equilibria", and that "numerical and analytical analyses strongly support the conjecture that the stategies [sic] calculated here are the unique global subgame perfect equilibria to the social distancing game". McAdams, Song and Zou prove a unique Nash-equilibrium trajectory in a model of equilibrium social activity in which economic benefits do not depend on how many others are active; their model differs from the one above in that agents are born into the population and the epidemic reaches a steady state, and activity yields economic benefits rather than distancing incurring a cost against a relative-risk function $s$ up to a vaccination time. Bauch and Earn analyzed vaccination as a game, and Funk, Salathé and Jansen reviewed behavior–disease models.

## Remarks

The source's claims beyond the statement above. Olson and Reluga state: "Computational results do exist for SIR social-distancing games [Reluga, 2010], but the establishment of a general synthetic proof of uniqueness remains an open problem" (Section 7, Discussion), after presenting "the initial steps toward a complete proof of the uniqueness of Nash equilibrium behavior in the SI variant of the fixed-duration social distancing game" (Section 1). The source is an unrefereed preprint.

## Depends on

None.

## Proof depends on

None.

## Expansion

A formal statement defines the controlled SIR system driven by the population strategy, the individual's Markov decision problem with values $V_S$, $V_I=-1$, $V_R=0$, the terminal condition $V_S(t_f)=0$ (or the infinite-horizon condition), and Nash and subgame perfect equilibria in feedback form. The open problem is the proposition `∃! c, IsSubgamePerfect s R₀ I₀ t_f c` for every admissible $s$ and parameters.

## Sources

- T. C. Reluga, *Game theory of social distancing in response to an epidemic*, PLoS Computational Biology 6 (2010), e1000793, section "The Social Distancing Game", equations (12)–(14). <https://doi.org/10.1371/journal.pcbi.1000793>
- D. McAdams, Y. Song and D. Zou, *Equilibrium social activity during an epidemic*, Journal of Economic Theory 207 (2023), 105591. <https://doi.org/10.1016/j.jet.2022.105591>
- C. D. Olson and T. C. Reluga, *Social distancing equilibria in games under conventional SI dynamics*, preprint, arXiv:2603.12107v3 (2026), Sections 1 and 7. <https://arxiv.org/abs/2603.12107v3>
- C. T. Bauch and D. J. D. Earn, *Vaccination and the theory of games*, Proceedings of the National Academy of Sciences 101 (2004), 13391–13394. <https://doi.org/10.1073/pnas.0403823101>
- S. Funk, M. Salathé and V. A. A. Jansen, *Modelling the influence of human behaviour on the spread of infectious diseases: a review*, Journal of the Royal Society Interface 7 (2010), 1247–1256. <https://doi.org/10.1098/rsif.2010.0142>
