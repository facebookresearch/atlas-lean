# Success probability for producing a chosen coin with a circuit reply

With independent uniform $n$-bit preimage and mask, give the serialized Boolean receiver circuit
the permutation image followed by the mask. If it returns a last-gate bit, use that bit as the
challenge and open honestly. Count the fraction of the $2^{2n}$ pairs for which the verified coin
has the specified target value. A receiver that sends no bit has success probability zero.

## Sources

- Arora and Barak, 8 January 2007 draft, §10.4.4, p. 202, <https://theory.cs.princeton.edu/complexity/book.pdf>. This specifies the receiver's experiment for the source's protocol, using finite circuit inputs and uniform ordered pairs.
