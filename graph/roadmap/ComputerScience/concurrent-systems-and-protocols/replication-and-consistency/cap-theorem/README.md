# The CAP theorem

In the asynchronous network model with at least two nodes, no implementation of a read/write data object guarantees both availability (every request received by a non-failing node eventually gets a response) and atomic consistency (linearizability) in all fair executions, including executions in which messages are lost. This stays impossible even when atomic consistency is required only in the fair executions in which no message is lost.

## Idea

A reader on one side of a partition cannot tell whether a write has completed on the other. Even with local timers, an available implementation cannot guarantee atomicity in every execution. What changes in Gilbert and Lynch's partially synchronous network is the loss-free case: known bounds on message delivery and local processing let a node wait long enough for a reply when no messages are lost, yet still answer after a timeout if the reply never arrives.

## Statements

- [The CAP theorem](the-cap-theorem.md)
- [CAP impossibility with local timers](cap-impossibility-with-timers.md)
- [Availability with atomicity in loss-free executions](availability-with-loss-free-atomicity.md)
- [Gilbert and Lynch's partially synchronous network](gilbert-lynch-partial-synchrony.md)
- [Read/write guarantees in a timed execution](timed-register-guarantees.md)
