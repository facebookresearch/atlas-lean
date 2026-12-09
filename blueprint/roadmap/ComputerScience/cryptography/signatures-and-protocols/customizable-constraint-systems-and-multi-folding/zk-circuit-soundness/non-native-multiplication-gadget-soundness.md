# Soundness of CRT and schoolbook non-native modular multiplication gadgets

A multi-limb non-native multiplication witness $(\mathbf{a}, \mathbf{b}, \mathbf{k}, \mathbf{r})$ satisfies $\mathrm{val}_B(\mathbf{a}) \mathrm{val}_B(\mathbf{b}) \equiv \mathrm{val}_B(\mathbf{r}) \pmod q$ soundly if the integer residual vanishes both modulo the native prime $p$ and modulo $2^L$ with $\gcd(p, 2^L) = 1$ and $p \cdot 2^L$ at least the limb-bound envelope.

Let $p > 2$ and $q$ be distinct primes, $B = 2^w$, $t \ge 1$ with $B^t \ge q$, and let $\mathbf{a}, \mathbf{b}, \mathbf{k}, \mathbf{r} \in \mathbb{F}_p^t$ have range-checked integer limb lifts satisfying $0 \le \mathrm{val}_B(\mathbf{a}) < U_a$, $0 \le \mathrm{val}_B(\mathbf{b}) < U_b$, $0 \le \mathrm{val}_B(\mathbf{k}) < U_k$, and $0 \le \mathrm{val}_B(\mathbf{r}) < U_r$. Fix a binary check modulus $M = 2^L$ (with $L \ge 1$, enforced by schoolbook carry-propagation constraints on the low limbs modulo $2^L$).

Define the integer residual

$$
\Delta = \mathrm{val}_B(\mathbf{a}) \cdot \mathrm{val}_B(\mathbf{b}) - \mathrm{val}_B(\mathbf{k}) \cdot q - \mathrm{val}_B(\mathbf{r}) \in \mathbb{Z}.
$$

**Theorem (CRT non-overflow soundness).** Suppose the limb range-check constraints enforce the non-overflow envelope bound

$$
\max\bigl(U_a U_b,\ U_k q + U_r\bigr) \le p \cdot 2^L,
$$

and the circuit enforces both (i) $\Delta \equiv 0 \pmod p$ (via the single native linear-quadratic equation $\sum a_j B^j \cdot \sum b_j B^j = (\sum k_j B^j) q + \sum r_j B^j$ in $\mathbb{F}_p$) and (ii) $\Delta \equiv 0 \pmod{2^L}$ (via range-checked schoolbook carry propagation over the low $L$ bits). Then $\Delta = 0$ in $\mathbb{Z}$, and consequently

$$
\mathrm{val}_B(\mathbf{a}) \cdot \mathrm{val}_B(\mathbf{b}) \equiv \mathrm{val}_B(\mathbf{r}) \pmod q.
$$

Conversely, omitting either the range check on $\mathbf{k}$ or the bound $\max(U_a U_b, U_k q + U_r) \le p \cdot 2^L$ allows a malicious prover to add multiples of $p \cdot 2^L$ to $\Delta$ and forge arbitrary false remainders $\mathbf{r}$ modulo $q$.

## Proof sketch

Since $\mathrm{val}_B(\mathbf{a}) \mathrm{val}_B(\mathbf{b}) \in [0, U_a U_b - 1]$ and $\mathrm{val}_B(\mathbf{k}) q + \mathrm{val}_B(\mathbf{r}) \in [0, U_k q + U_r - 1]$, the integer difference $\Delta$ satisfies the strict inequality $|\Delta| < \max(U_a U_b, U_k q + U_r) \le p \cdot 2^L$. Because $p$ is an odd prime, $\gcd(p, 2^L) = 1$, so by the Chinese Remainder Theorem $\Delta \equiv 0 \pmod p$ and $\Delta \equiv 0 \pmod{2^L}$ together imply $p \cdot 2^L \mid \Delta$. The strict bound $|\Delta| < p \cdot 2^L$ forces $\Delta = 0$ in $\mathbb{Z}$, immediately implying $\mathrm{val}_B(\mathbf{a}) \mathrm{val}_B(\mathbf{b}) = \mathrm{val}_B(\mathbf{k}) q + \mathrm{val}_B(\mathbf{r}) \equiv \mathrm{val}_B(\mathbf{r}) \pmod q$.

## Depends on

- [Multi-limb representation for non-native field arithmetic in ZK circuits](non-native-field-arithmetic-limb-encoding.md)
- [Soundness and completeness of the k-bit decomposition range-check gadget](soundness-of-bit-decomposition-range-check.md)
- [Completeness, soundness, and determinism of ZK arithmetic circuits](circuit-completeness-soundness-determinism.md)

## Proof depends on

- [Multi-limb representation for non-native field arithmetic in ZK circuits](non-native-field-arithmetic-limb-encoding.md)
- [Soundness and completeness of the k-bit decomposition range-check gadget](soundness-of-bit-decomposition-range-check.md)

## Sources

- D. S. Dummit and R. M. Foote, *Abstract Algebra*, 3rd ed., John Wiley & Sons, 2004, Section 7.6 (Chinese Remainder Theorem).
- A. Kosba, C. Papamanthou, and E. Shi, "xJsnark: A Framework for Efficient Verifiable Computation", *2018 IEEE Symposium on Security and Privacy (S&P)*, IEEE, 2018, Section IV.B (multi-limb non-native arithmetic) ([DOI 10.1109/SP.2018.00018](https://doi.org/10.1109/SP.2018.00018)).
- A. Ozdemir, R. S. Wahby, B. Whitehat, and D. Boneh, "Scaling Verifiable Computation Using Efficient Set Accumulators", *USENIX Security Symposium 2020*, Sections 2.2 and 4.3 (range-checked quotient-remainder advice) ([USENIX Security 2020](https://www.usenix.org/conference/usenixsecurity20/presentation/ozdemir)).
