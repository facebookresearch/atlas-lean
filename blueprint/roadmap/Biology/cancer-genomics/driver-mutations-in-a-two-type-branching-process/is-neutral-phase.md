# The homeostatic phase of the multistage model

**The homeostatic phase of the multistage model** (Zhang–Bozic model (1) with types
`0, …, k` at homeostasis). There are `N` founders, all of type `0` at time `0`. A cell of type
`i ≤ k` neither divides nor dies and mutates into type `i + 1` at rate `u i`, so the lineage of
founder `n` is a single cell, and `W n i` is the time it spends in type `i` (`i ≤ k`), on the
probability space `(Ω, P)`. The predicate states:

* the mutation rates `u 0, …, u k` are positive and pairwise distinct (the source's
  Assumption 1);
* each holding time `W n i` (`i ≤ k`) is measurable and exponential of rate `u i`;
* within each lineage the holding times `W n 0, …, W n k` are independent;
* the lineages are independent: the vectors `(W n 0, …, W n k)`, `n < N`, are independent.

This is the jump-chain/holding-time description of the homeostatic phase of the branching
process; the two independence fields together say that all `N (k + 1)` holding times are
independent. Nothing is assumed about `W n i` for `i > k` or about the rates `u i` for `i > k`.
Units: rates per unit time, times in the same unit.

## Sources

- R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, model (1) and Appendix A, Assumption 1; Appendix A.2 (holding times `Exp(u_i)`) and Appendix A.3 (independent lineages).
