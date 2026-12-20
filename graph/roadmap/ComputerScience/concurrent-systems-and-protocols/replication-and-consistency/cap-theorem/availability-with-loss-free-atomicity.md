# Availability with atomicity in loss-free executions

In Gilbert and Lynch's partially synchronous network, a single read/write register can be implemented with both of the following guarantees:

- Every execution satisfies availability, regardless of which messages are lost.
- Every loss-free execution satisfies atomic consistency.

The implementation stores the register at a designated node. When a node forwards a request to it, the deadline for a reply is $2t_{\mathrm{msg}} + t_{\mathrm{local}}$ after sending, where $t_{\mathrm{msg}}$ bounds delivery and $t_{\mathrm{local}}$ bounds the delay before processing a received message.

The timeout convention here is that receipt of a matching reply at or before the deadline cancels the fallback, even if the requester processes the reply later. Only if no such reply arrives by the deadline does the requester answer locally, using its best known value for a read or acknowledging a write.

## Depends on

- [Gilbert and Lynch's partially synchronous network](gilbert-lynch-partial-synchrony.md)
- [Read/write guarantees in a timed execution](timed-register-guarantees.md)

## Proof depends on

None.

## Sources

- S. Gilbert and N. Lynch, "Brewer's conjecture and the feasibility of consistent, available, partition-tolerant web services", *ACM SIGACT News* 33(2):51–59, 2002, [author's copy](https://www.comp.nus.edu.sg/~gilbert/pubs/BrewersConjecture-SigAct.pdf), §4.3, with the centralised protocol of §3.2.1 and the timing bounds of §4.1.
