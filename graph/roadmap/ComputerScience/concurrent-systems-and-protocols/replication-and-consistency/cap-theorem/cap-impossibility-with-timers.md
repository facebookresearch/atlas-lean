# CAP impossibility with local timers

Consider [Gilbert and Lynch's partially synchronous network](gilbert-lynch-partial-synchrony.md) with at least two nodes. Assume the receptiveness, feasibility and locality conditions stated there. Clients can request reads and writes of a single register at any node, and some write can change the initial value.

No implementation can guarantee both availability and atomic consistency in every execution, including executions with arbitrary message loss.

## Depends on

- [Gilbert and Lynch's partially synchronous network](gilbert-lynch-partial-synchrony.md)
- [Read/write guarantees in a timed execution](timed-register-guarantees.md)

## Proof depends on

None.

## Informally uses

- [The CAP theorem](the-cap-theorem.md)

## Sources

- S. Gilbert and N. Lynch, "Brewer's conjecture and the feasibility of consistent, available, partition-tolerant web services", *ACM SIGACT News* 33(2):51–59, 2002, [author's copy](https://www.comp.nus.edu.sg/~gilbert/pubs/BrewersConjecture-SigAct.pdf), §4.2, Theorem 2 and its proof, with the setup from §3.1, proof of Theorem 1.
