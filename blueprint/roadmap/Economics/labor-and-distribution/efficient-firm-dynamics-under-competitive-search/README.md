
# Efficient firm dynamics under competitive search

In a frictional labor market where firms with decreasing returns, idiosyncratic and aggregate productivity shocks, entry and exit compete for unemployed workers, Kaas and Kircher reduce the planning problem to a recursive equation for the social value of a single firm, given the social value of a worker in each aggregate state; for every such vector of worker values that equation has exactly one bounded solution.

## Idea

The planner's resource constraint ties every firm to the common pool of unemployed workers. The source prices a worker at the multiplier $\mu_i$ on that constraint and uses it to split the planning problem into one problem per firm (its Lemma A.4, not stated here); the firm's value $G(L, x, i)$ then depends only on the firm's own state and on the vector $M$ of worker values, not on the distribution of firms. Given $M$, the right-hand side of the firm's Bellman equation is monotone and discounts by $\beta$, so Blackwell's conditions make it a contraction and the Banach fixed-point theorem gives a unique bounded value function, reached by value iteration. The source then pins down $M$ with the entry condition and shows that a solution with positive entry in every history solves the planning problem (its Proposition 4) and that the planning solution is decentralized by a competitive search equilibrium with long-term contracts (its Proposition 5); those results are not stated here.

## Statements

- [The firm social-value equation has exactly one bounded solution](firm-social-value-equation-has-a-unique-bounded-solution.md)
- [Planning problem with firm dynamics and search frictions](planning-problem-with-firm-dynamics-and-search-frictions.md): the environment and the sequential planning problem
- [Firm social-value equation](firm-social-value-equation.md): the firm-level Bellman operator given worker values, and the entry condition

## Sources
- L. Kaas and P. Kircher, "Efficient firm dynamics in a frictional labor market", *American Economic Review* 105(10):3030–3060, 2015, <https://doi.org/10.1257/aer.20131702>
