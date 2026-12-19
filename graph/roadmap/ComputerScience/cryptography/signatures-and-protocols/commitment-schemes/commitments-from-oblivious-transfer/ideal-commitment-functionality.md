# The ideal commitment-with-abort functionality

The ideal *commitment with abort* functionality for a single bit, between a sender and a receiver, has a private state that is one of: *empty*, *committed* to a bit $b$, *opened* with a bit $b$, or *aborted*; by convention, a session starts empty. The sender issues commands: *commit* to a bit $b$, *open*, or *abort*. A command moves the state as follows:

- from *empty*, *commit* to $b$ moves to *committed* to $b$; *open* and *abort* move to *aborted*;
- from *committed* to $b$, *open* moves to *opened* with $b$ and *abort* moves to *aborted*; a further *commit* leaves the state unchanged, so the first commitment fixes the bit;
- from *opened* with $b$, and from *aborted*, every command leaves the state unchanged.

## Remarks

The source's claims beyond the statement above. [Before opening, the receiver learns only that a commitment was made](../the-ideal-commitment-with-abort-functionality/poll-view-committed-eq.md) (Section 2.2, Figure 1).

## Sources

- Ran Canetti and Marc Fischlin, "Universally Composable Commitments", Advances in Cryptology – CRYPTO 2001, LNCS 2139, 2001, pp. 19–40, Section 2.2, Figure 1 (the commitment functionality $\mathcal F_{\mathrm{COM}}$, whose commit and open rules this page follows, with an explicit aborted state).
- Ronald Cramer, "Introduction to Secure Computation", Revised version of the 1998 Aarhus Summer School lecture, 2000.
