# Polynomial commitment interface and correctness

At degree bound $t$, setup samples a public and a secret key for the security parameter. The public key fixes a prime field and the operations on formal polynomials of degree at most $t$ over that field. Every honest commitment opens to its polynomial, and at every index every witness sampled using that same opening information verifies the true value. No operation after setup uses the secret key. This is an interface of probability laws and verification decisions, without a running-time or secrecy guarantee.

## Idea

A full opening reveals the coefficients. An evaluation opening answers just one question about them. Correctness says that honest answers are accepted; binding asks separately whether incompatible answers can both be accepted.

## Statements

- [Polynomial Commitment Scheme](polynomial-commitment-scheme.md)
- [Polynomial Commitment Message](polynomial-commitment-message.md)
- [Polynomial Commitment Open](polynomial-commitment-open.md)
- [Polynomial Commitment Evaluation](polynomial-commitment-evaluation.md)
- [Polynomial Commitment Honest](polynomial-commitment-honest.md) — Combines full and point correctness for each honest commitment outcome.
- [Polynomial Binding Conflict](polynomial-binding-conflict.md)
- [Evaluation Binding Conflict](evaluation-binding-conflict.md)
