# External writes in UC

In universal composability (UC), a protocol is code for a probabilistic Turing
machine. The security experiment also has an environment, which supplies
inputs and produces the experiment's output bit, and an adversary, which
communicates with the protocol over the backdoor interface.

Each copy of a machine in a run is an *instance*. Its **extended identity** is the
pair of its code and its identifier. The environment has identifier $0$; for
other instances the identifier is a pair $(p,s)$ of a party identifier $p$ and
a session identifier $s$. Extended identities distinguish instances uniquely.

An **external write** requests that a message be appended to one of another
instance's three communication tapes: input for calls, subroutine output for
replies, or backdoor for traffic with the adversary. The sender can disclose
or withhold its extended identity. A control function can change or forbid a
request. There are two ways to address the recipient:

- A **forced write** names the full extended identity. If it is absent, a new
  instance is created with that identity, running the specified code.
- A **non-forced write** gives a predicate on extended identities. Among
  existing instances that satisfy it, the earliest created receives the
  message. If none qualifies, the write fails.

Only one instance is active at a time. A successful write passes control to
the recipient; a failed write returns control to the initial instance, the
environment in the UC security experiment.

## Sources

- Daniel Rausch, Ralf Küsters and Céline Chevalier, [*Embedding the UC Model into the IITM Model*](https://iacr.org/archive/eurocrypt2022/132760323/132760323.pdf), EUROCRYPT 2022, §2.1, pp. 5 to 7 of the IACR copy (machines, external writes and the security experiment).
