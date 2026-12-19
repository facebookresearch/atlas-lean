# Perfect zero-knowledge arguments for NP from any one-way permutation

Naor, Ostrovsky, Venkatesan and Yung used interactive hashing to turn any one-way permutation into a perfectly hiding commitment, giving perfect zero-knowledge arguments for every NP language.

**Theorem (Naor–Ostrovsky–Venkatesan–Yung, 1998).** If one-way permutations exist, then there is a bit-commitment scheme that is perfectly hiding (the receiver's view is independent of the committed bit, even for computationally unbounded receivers) and computationally binding (no probabilistic polynomial-time sender can open a commitment to both values except with negligible probability). The commitment phase uses interactive hashing with $n - 1$ rounds for $n$-bit inputs. Consequently every language in $\mathrm{NP}$ has a perfect zero-knowledge argument system.

## Expansion

The sender picks $x$ and computes $y = \pi(x)$ for the one-way permutation $\pi$; in interactive hashing the receiver sends linearly independent random vectors $h_1, \dots, h_{n-1}$ and the sender replies with $\langle h_i, y \rangle$, which leaves exactly two candidates $y_0, y_1$ consistent with the transcript. The sender commits to $b$ by sending $b \oplus [y = y_1]$. Hiding is perfect because the transcript is symmetric in the two candidates, and binding holds because opening both ways requires inverting $\pi$ on a candidate the sender did not choose, which happens only if interactive hashing lets the sender steer both candidates, an event of negligible probability.

Key unstated prerequisites needed before this node is ready for formalization:

- One-way permutations and the binding property of interactive hashing.
- Perfectly hiding commitments and zero-knowledge arguments.
- Zero-knowledge proofs for NP-complete languages via commitments.

## Depends on

- [Naor's bit commitment from a pseudorandom generator](naor-bit-commitment.md)

## Proof depends on

- [Naor's bit commitment from a pseudorandom generator](naor-bit-commitment.md)
- [Goldreich–Micali–Wigderson: zero-knowledge proofs for NP from one-way functions](gmw-zero-knowledge-for-np.md)

## Sources

- M. Naor, R. Ostrovsky, R. Venkatesan and M. Yung, "Perfect Zero-Knowledge Arguments for NP Using Any One-Way Permutation", J. Cryptology 11(2) (1998), 87–108, [https://doi.org/10.1007/s001459900037](https://doi.org/10.1007/s001459900037) (main theorem on perfectly hiding commitments from one-way permutations).
