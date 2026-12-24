# Caller compliance for universal composition

Let $\rho$ be a calling protocol and let $\phi$ and $\pi$ be the original
and replacement protocols, respectively. An identity bound $\xi$ is a
polynomial-time predicate that selects allowed extended identities. The
selection may depend on the entire system configuration when the input is
sent, including the states of all machine instances.

The caller $\rho$ is **$(\pi,\phi,\xi)$-compliant** if the following hold in
every run, taking the instances of all sessions of $\rho$ together:

1. Each such instance uses only forced writes when addressing an input tape.
   It ignores subroutine outputs whose senders withhold their extended
   identities.
2. No pair of external write requests from these instances specifies the same
   session identifier with code $\pi$ in one request and code $\phi$ in the
   other.
3. Whenever such an instance supplies input to a machine running $\pi$ or
   $\phi$, the **sender's** extended identity satisfies $\xi$ at that point.

## Depends on

- [External writes in UC](uc-external-writes.md)
- [Protocol sessions in UC](uc-protocol-sessions.md)

## Sources

- Daniel Rausch, Ralf Küsters and Céline Chevalier, [*Embedding the UC Model into the IITM Model*](https://publ.sec.uni-stuttgart.de/rauschkuesterschevalier-eurocrypt-2022.pdf), EUROCRYPT 2022, §2.1, pp. 8 to 9 of the authors' Stuttgart copy (identity bounds before Definition 1 and compliance before Theorem 1).
