# Private and social phase equations for a commuting SIS model

The right-hand side of the commuting SIS equations, in susceptible and infected triples.
Each triple lists non-commuters, private-phase commuters and social-phase commuters. The forces
`Λ` and `Λc` take the susceptible and infected totals in their respective phases. Private
infection pools the first two groups; recovery at rate `ρ` occurs only there. For each status
with social time fraction `τ` (`τS` or `τI`), commuters leave home at rate `1/(1-τ)` and
return at rate `1/τ` per day. The model uses fractions strictly between zero and one.

## Sources

- [H. Seno, *An SIS model for the epidemic dynamics with two phases of the human day-to-day activity* (model (3), constraints (4)–(5))](<https://doi.org/10.1007/s00285-020-01491-0>) (not read; unverified).
