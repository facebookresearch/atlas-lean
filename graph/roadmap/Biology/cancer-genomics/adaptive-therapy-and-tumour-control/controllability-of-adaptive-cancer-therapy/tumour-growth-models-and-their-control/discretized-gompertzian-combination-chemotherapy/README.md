# Discretized Gompertzian combination chemotherapy

Combination chemotherapy planned on a log-transformed Gompertz tumor model with one-compartment drug kinetics, fractional log-kill above an effective-concentration threshold, and kill effectiveness that decays as resistance develops. Forward-Euler discretization turns the planning problem into a mixed-integer linear program; the articles record when the discretization is stable and order-preserving, and how a binary-division branching process seeds the initial resistant subpopulations.

- [Binary-division mutation branching process: one-generation transition kernel](transition-kernel.md)
- [Well-posedness of the concentration and log-Gompertz equations](log-gompertz-well-posedness.md)
- [One-compartment concentration solves the constant-input equation](constant-input-concentration.md)
- [Forward-Euler stability of drug concentration](concentration-euler-stability.md)
- [Forward-Euler stability of the log-population](log-population-euler-stability.md)
- [Dose monotonicity for the Euler log-population](dose-monotonicity.md)
- [Expected resistant subpopulations in a binary-division mutation branching process](expected-resistant-subpopulations-in-a-binary-division-mutation-branching-process.md)
