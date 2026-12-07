# Basis-tracking dynamic flux balance analysis

Dynamic flux balance analysis couples microbial growth and nutrient depletion to a linear program solved at every time step. Because the optimal basis of that linear program typically stays optimal over intervals of time, the fluxes can be followed as a linear function of the time-varying bounds and the program re-solved only when the tracked basic solution would become infeasible.

- [Optimal basis stays optimal while feasible](optimal-basis-stays-optimal-while-feasible.md)
- [Some basis has feasible optimal velocity](some-basis-has-feasible-optimal-velocity.md)
- [Auxiliary LP picks a basis with optimal velocity](auxiliary-lp-picks-a-basis-with-optimal-velocity.md)
- [When a basic optimal solution is degenerate](when-a-basic-optimal-solution-is-degenerate.md)
