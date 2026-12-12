# Free riding in multi-hospital kidney exchange

No mechanism that guarantees hospitals at least their internal matches can always maximize transplants, but in large random pools such individually rational mechanisms lose little efficiency.

**Setting.** A kidney exchange pool whose pairs are partitioned among hospitals; allocations use cycles of length at most $k$. An allocation is individually rational if each hospital gets at least as many transplants as it could arrange from its own pairs alone. A mechanism collects the pairs hospitals reveal and chooses an allocation.

**Theorem (Ashlagi and Roth 2014).** (i) For $k\ge3$ there are pools in which no individually rational allocation is maximum, so no mechanism that makes full revelation individually rational for every hospital always maximizes the number of transplants. (ii) Consider the random model of the source: the number of hospitals grows, the size of each hospital stays bounded, and pairs are drawn independently with fixed blood-type frequencies and tissue-type incompatibility probabilities. With high probability an individually rational allocation then exists whose number of transplants falls short of the maximum by only a small fraction of the pool, and there is a mechanism under which full revelation is an approximate equilibrium for hospitals with small efficiency loss.

## Expansion

- Construct small pools with three-cycles where any maximum allocation leaves some hospital below its internal optimum.
- Analyze random compatibility graphs to show that individual rationality costs only a small fraction of transplants, and determine under which assumptions on hospital sizes and compatibility this fraction vanishes, that is, the loss divided by the number of pairs tends to zero in probability. This uses the random model and not size alone: a pool made of many separate copies of a small conflict, an internal two-cycle sharing one pair with the only three-cycle, always loses one third.
- Design a mechanism that protects internal matches and show that withholding pairs gains little.

## Depends on

- [Kidney exchange pools, allocations and individual rationality](../multi-hospital-kidney-exchange/kidney-exchange-pools-allocations-and-individual-rationality.md)

## Proof depends on

None.

## Sources

- [Ashlagi and Roth, Free riding and participation in large scale, multi-hospital kidney exchange, Theoretical Economics 9 (2014), 817-863](https://doi.org/10.3982/te1357)
