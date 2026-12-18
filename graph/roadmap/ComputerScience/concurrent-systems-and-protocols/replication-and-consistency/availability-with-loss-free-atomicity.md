# Availability with atomicity in loss-free executions

In Gilbert and Lynch's partially synchronous network, a single read/write register can be implemented with both of the following guarantees:

- Every execution satisfies availability, regardless of which messages are lost.
- Every loss-free execution satisfies atomic consistency.

The same implementation provides both guarantees. It uses one designated node to store the register and a timeout of $2t_{\mathrm{msg}} + t_{\mathrm{local}}$ for a reply from that node, where $t_{\mathrm{msg}}$ bounds delivery and $t_{\mathrm{local}}$ bounds the delay before processing a received message.

## Depends on

- [Gilbert and Lynch's partially synchronous network](gilbert-lynch-partial-synchrony.md)
- [Read/write guarantees in a timed execution](timed-register-guarantees.md)

## Sources

- S. Gilbert and N. Lynch, "Brewer's conjecture and the feasibility of consistent, available, partition-tolerant web services", *ACM SIGACT News* 33(2):51–59, 2002, [author's copy](https://www.comp.nus.edu.sg/~gilbert/pubs/BrewersConjecture-SigAct.pdf), §4.3, with the centralised protocol of §3.2.1 and the timing bounds of §4.1.
