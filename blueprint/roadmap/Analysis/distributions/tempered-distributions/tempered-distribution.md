# Tempered distributions with the native pointwise topology

For n≥1 and a Hausdorff complex topological vector space F, the tempered distributions S_prime(R^n,F) are the continuous complex-linear maps S(R^n)→F. Give this carrier the topology of pointwise convergence on Schwartz tests: u_i→u exactly when u_i(phi)→u(phi) in F for every phi∈S. For F=C this is the weak dual topology sigma(S_prime,S).

## Construction

This is the native PointwiseConvergenceCLM definition TemperedDistribution. The displayed topology is the coarsest making each test evaluation continuous. A strong dual topology on the same carrier requires a separate construction and is not identified with this native topology.

## Depends on

- [The native Schwartz function space and its defining topology](../schwartz-space/schwartz-function-space.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, TemperedDistribution and its pointwise topology, regular Lp embeddings and Fourier operator — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean), TemperedDistribution abbreviation, lines49–56, and the immediately following pointwise-versus-strong topology notice.
- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [source edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), §6.1 continuous Schwartz-functional carrier.
