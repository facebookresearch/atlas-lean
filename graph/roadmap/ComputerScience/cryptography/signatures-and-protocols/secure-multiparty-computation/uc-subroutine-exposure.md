# Subroutine exposure in UC

A protocol $\pi$ is **subroutine exposing** if each session of $\pi$ offers
its adversary a membership test. The adversary supplies an extended identity
of its choice and can tell from the answer whether an instance with that
identity belongs to that session, including its subroutines.

## Depends on

- [External writes in UC](uc-external-writes.md)
- [Protocol sessions in UC](uc-protocol-sessions.md)

## Sources

- Daniel Rausch, Ralf Küsters and Céline Chevalier, [*Embedding the UC Model into the IITM Model*](https://iacr.org/archive/eurocrypt2022/132760323/132760323.pdf), EUROCRYPT 2022, §2.1, p. 8 of the IACR copy (subroutine exposure before Theorem 1).
