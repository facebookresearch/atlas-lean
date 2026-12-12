# Acemoglu-Restrepo stable balanced growth with automation

In a task-based growth model where automation displaces labor from old tasks and new labor-intensive tasks reinstate it, endogenous research directs effort between the two; the economy has a balanced growth path with constant labor share, and automation that runs ahead is self-correcting.

**Setting.** Output aggregates a unit measure of tasks $i\in[N-1,N]$ with elasticity $\varsigma>0$. Tasks $i\le I$ are automated and can be performed by capital with unit productivity; labor has productivity $\gamma(i)=e^{Ai}$, $A>0$, increasing in $i$, so labor has comparative advantage in newer tasks. The state is $n=N-I\in(0,1)$, the measure of tasks not yet automated. Research effort is split between raising $I$ (automation) and raising $N$ (new tasks), each with constant-returns innovation technologies, and the returns to each type of research depend on the effective wage-rental ratio, which is an increasing function of $n$. Households have CRRA preferences with $\rho>0$.

**Theorem (Acemoglu and Restrepo 2018).** In the interior two-innovation regime, suppose the equilibrium research-return gap changes sign across the admissible interval of $n$, so that both research sectors can operate at equal returns. At the associated interior balanced-growth point $n^*\in(0,1)$, the labor share is constant and output, capital and wages grow at a common constant rate. Under the source's conditions on the innovation technologies and the elasticity $\varsigma$, the interior balanced growth path is unique and locally stable: if $n$ falls below $n^*$, the lower effective cost of labor reduces the returns to automation and raises the returns to new tasks until $n$ returns to $n^*$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Solve the static equilibrium: given $(I,N,K,L)$, a threshold task separates capital-performed from labor-performed tasks and factor prices follow from the task aggregator.
- Express the effective wage-rental ratio and the labor share as functions of $n$ alone along paths with balanced capital, and show both increase with $n$.
- Derive the research arbitrage condition equating returns to automation and to new tasks; its unique interior solution defines $n^*$, and the sign of $\dot n$ around it gives local stability.

## Sources

- [Acemoglu and Restrepo, The race between machine and man: implications of technology for growth, factor shares and employment (2016), working-paper version of American Economic Review 108 (2018)](https://doi.org/10.3386/w22252)
