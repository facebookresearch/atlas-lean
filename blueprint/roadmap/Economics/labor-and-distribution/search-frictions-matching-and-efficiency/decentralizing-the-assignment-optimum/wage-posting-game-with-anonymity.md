# Wage-posting game with anonymity

In the [assignment economy with coordination frictions](../assignment-with-coordination-frictions/assignment-economy-with-coordination-frictions.md), each type-$m$ worker has a name $(m, i)$ with $i \in [0, \mu_m]$, and each type-$n$ firm has a name $(n, j)$ with $j \in [0, \nu_n]$ and one job. The *wage-posting game* has three stages:

1. each firm $(n, j)$ posts a wage $w_{m,(n,j)} \in \mathbb R$ for each worker type $m$;
2. each worker observes all posted wages and applies to exactly one firm;
3. each firm that receives at least one application hires exactly one of its applicants and pays the wage it posted for that applicant's type; a hired type-$m$ worker at a type-$n$ firm produces $x_{m,n}$.

Agents are risk neutral. A worker hired at wage $w$ receives $w$, a type-$n$ firm that hires a type-$m$ worker at wage $w$ receives $x_{m,n} - w$, and unhired workers and unfilled jobs receive nothing.

The game is played under the *anonymity restriction*: firms' wages and hiring decisions depend on workers only through their types, and in every subgame all workers of the same type use the same mixed application strategy, a probability distribution over firms that maximizes their expected income given the posted wages and the other workers' strategies.

## Depends on

- [Assignment economy with coordination frictions](../assignment-with-coordination-frictions/assignment-economy-with-coordination-frictions.md)

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- R. Shimer, "The assignment of workers to jobs in an economy with coordination frictions", *Journal of Political Economy* 113(5):996–1025, 2005, <https://doi.org/10.1086/444551> (version read: the typeset journal article on the author's site, <https://home.uchicago.edu/~shimer/wp/published/assignment.pdf>): Section II.C (the three-stage game and the anonymity restriction, with footnote 4) and Section IV.A (type-contingent wage offers, footnote 5).
