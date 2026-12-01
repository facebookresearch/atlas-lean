
# Efficient firm dynamics under competitive search

In a frictional labor market where firms with decreasing returns, idiosyncratic and aggregate productivity shocks, entry and exit compete for unemployed workers, Kaas and Kircher write a recursive equation for the social value of a single firm, given the social value of a worker in each aggregate state. When recruitment costs are nonnegative and vanish without vacancies and employment is bounded by a constant $\bar L$, that equation has exactly one bounded solution for every vector of worker values.

## Idea

The planner's resource constraint ties every firm to the common pool of unemployed workers. The source prices a worker at the multiplier $\mu_i$ on that constraint; the firm social-value equation then involves only the firm's own state and the vector $M$ of worker values. Given $M$, the right-hand side of the firm's Bellman equation is monotone and discounts by $\beta$, so Blackwell's conditions make it a contraction and the Banach fixed-point theorem gives a unique bounded value function, reached by value iteration. That the multipliers characterize planning solutions (the source's Lemma A.4(b)) and that a solution with positive entry in every history solves the planning problem (its Proposition 4(a)) are planned statements of this card, still to break down. The existence of $M$ for small shocks (its Proposition 4(b)) and the decentralization by a competitive search equilibrium (its Proposition 5) are not stated here.

## Statements

- [The firm social-value equation has exactly one bounded solution](firm-social-value-equation-has-a-unique-bounded-solution.md)
- [Planning problem with firm dynamics and search frictions](planning-problem-with-firm-dynamics-and-search-frictions.md): the environment and the sequential planning problem
- [Firm social-value equation](firm-social-value-equation.md): the firm-level Bellman operator given worker values, and the entry condition
- [Multipliers on the resource constraint characterize planning solutions](multipliers-characterize-planning-solutions.md): still to break down
- [Positive-entry solutions of the firm equations solve the planning problem](positive-entry-solutions-solve-the-planning-problem.md): still to break down

## Sources
- L. Kaas and P. Kircher, "Efficient firm dynamics in a frictional labor market", *American Economic Review* 105(10):3030–3060, 2015, <https://doi.org/10.1257/aer.20131702>
