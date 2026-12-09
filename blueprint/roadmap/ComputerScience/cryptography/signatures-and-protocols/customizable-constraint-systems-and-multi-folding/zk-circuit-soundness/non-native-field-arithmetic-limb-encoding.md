# Multi-limb representation for non-native field arithmetic in ZK circuits

To verify arithmetic in a foreign prime field $\mathbb{F}_q$ inside a circuit over a native prime field $\mathbb{F}_p$ ($q \neq p$), each element $a \in [0, q)$ is encoded as a base-$2^w$ limb vector $(a_0, \dots, a_{t-1}) \in \mathbb{F}_p^t$ with explicit per-limb range bounds preventing native wraparound.

Let $p$ and $q$ be distinct primes (for instance, emulating secp256k1 or BN254 base-field arithmetic inside a scalar-field circuit). Fix a limb bit-width $w \ge 1$ and limb count $t \ge 1$ such that $2^{w t} \ge q$, and define the base $B = 2^w$.

1. **Limb encoding:** An integer $a \in \mathbb{Z}_{\ge 0}$ is represented by a tuple of $t$ native field elements $\mathbf{a} = (a_0, \dots, a_{t-1}) \in \mathbb{F}_p^t$ associated with integer lifts $\hat{a}_j \in [0, M_j)$ (canonical limbs satisfy $M_j = B = 2^w$, while lazy-carry representations allow $M_j > B$) representing the integer value

$$
\mathrm{val}_B(\mathbf{a}) = \sum_{j=0}^{t-1} \hat{a}_j B^j \in \mathbb{Z}_{\ge 0}.
$$

2. **Polynomial interpretation:** Viewing $\mathbf{a}$ as the polynomial $A(X) = \sum_{j=0}^{t-1} \hat{a}_j X^j \in \mathbb{Z}[X]$ satisfies $A(B) = \mathrm{val}_B(\mathbf{a})$.
3. **CRT / dual-modulus witness structure:** To prove $a \cdot b \equiv r \pmod q$ without reducing modulo $q$ inside $\mathbb{F}_p$, the prover supplies a non-negative integer quotient limb vector $\mathbf{k} = (k_0, \dots, k_{t-1})$ and remainder limb vector $\mathbf{r} = (r_0, \dots, r_{t-1})$ intended to satisfy the exact integer identity

$$
\mathrm{val}_B(\mathbf{a}) \cdot \mathrm{val}_B(\mathbf{b}) = \mathrm{val}_B(\mathbf{k}) \cdot q + \mathrm{val}_B(\mathbf{r}) \qquad (\text{in } \mathbb{Z}),
$$

verified inside $\mathbb{F}_p$ by combining a native-modulus check (modulo $p$) with a binary-modulus check (modulo $2^{L}$ via carry-checked schoolbook limb equations) such that $p \cdot 2^{L}$ exceeds the maximum possible absolute value of the integer residual.

## Depends on

- [Relational semantics of an arithmetic constraint system](arithmetic-constraint-system-semantics.md)
- [Soundness and completeness of the k-bit decomposition range-check gadget](soundness-of-bit-decomposition-range-check.md)

## Proof depends on

None.

## Sources

- A. Kosba, C. Papamanthou, and E. Shi, "xJsnark: A Framework for Efficient Verifiable Computation", *2018 IEEE Symposium on Security and Privacy (S&P)*, IEEE, 2018, Section IV.B (multi-limb non-native arithmetic) ([DOI 10.1109/SP.2018.00018](https://doi.org/10.1109/SP.2018.00018)).
- A. Ozdemir, R. S. Wahby, B. Whitehat, and D. Boneh, "Scaling Verifiable Computation Using Efficient Set Accumulators", *USENIX Security Symposium 2020*, Sections 2.2 and 4.3 (range-checked quotient-remainder advice) ([USENIX Security 2020](https://www.usenix.org/conference/usenixsecurity20/presentation/ozdemir)).
- D. S. Dummit and R. M. Foote, *Abstract Algebra*, 3rd ed., John Wiley & Sons, 2004, Section 7.6 (Chinese Remainder Theorem).
