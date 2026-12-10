# Matroid secretary problem: optimum and payoff

For a matroid secretary instance `P` on a
finite type and a causal strategy `A`:
* the offline optimum `P.opt` is the largest total weight `∑_{e ∈ I} w(e)` of an independent set
  `I`, and is attained;
* the expected accepted weight is `∑_σ Pr[σ] · w(accepted A (arrivals σ))` over the uniform
  arrival law;
* if `A` is feasible for `P.matroid`, its expected accepted weight is at most `P.opt`.
Unlike the model in §2 of the source, this statement permits an empty ground type.
No competitive-ratio guarantee is asserted.

## Sources

- Moshe Babaioff, Nicole Immorlica and Robert Kleinberg, *Matroids, Secretary Problems, and Online Mechanisms*, Proceedings of the 18th ACM-SIAM Symposium on Discrete Algorithms (SODA), 2007, pp. 434–443, §2.
