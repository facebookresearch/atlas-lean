# Strong unforgeability of GPV hash-and-sign lattice signatures

The GPV hash-and-sign lattice signature scheme instantiated with a preimage-sampleable trapdoor function is strongly existentially unforgeable under chosen-message attacks in the random oracle model under SIS.

Let $(n, m, q, s)$ satisfy the trapdoor-generation and $\mathsf{SamplePre}$ hypotheses with prime $q = \mathrm{poly}(n)$, $m \ge 5 n \log_2 q$, and $s \ge L \cdot \omega(\sqrt{\log m})$. Define the *GPV hash-and-sign signature scheme* with random oracle $H : \{0, 1\}^* \to \mathbb{Z}_q^n$:

- $\mathsf{KeyGen}(1^n)$: run $(A, T_A) \leftarrow \mathsf{TrapGen}(1^n)$, outputting $vk = A$ and $sk = T_A$.
- $\mathsf{Sign}(sk, M)$: return a stored signature if $M$ was already signed (alternatively, in the stateless salted variant, sample a fresh salt $r \in \{0, 1\}^n$ and output $(r, e)$ with $e \leftarrow \mathsf{SamplePre}(A, T_A, H(M, r), s)$); otherwise sample $e \leftarrow \mathsf{SamplePre}(A, T_A, H(M), s)$ and output $e$.
- $\mathsf{Verify}(vk, M, e)$ (respectively $\mathsf{Verify}(vk, M, (r, e))$): accept if and only if $e \in \mathbb{Z}^m$, $0 < \|e\|_2 \le s \sqrt{m}$, and $A e \equiv H(M) \pmod q$ (respectively $A e \equiv H(M, r) \pmod q$).

**Theorem (Gentry–Peikert–Vaikuntanathan).** If $\ell_2\text{-}\mathrm{SIS}_{n, m, q, 2 s \sqrt{m}}$ is hard, then the GPV signature scheme is strongly existentially unforgeable under chosen-message attacks (SUF-CMA) in the random oracle model. Concretely, any adversary forging with probability $\varepsilon$ yields an $\ell_2\text{-}\mathrm{SIS}_{n, m, q, 2 s \sqrt{m}}$ solver with advantage at least $(1 - 2^{-\Omega(m)}) \varepsilon - \mathrm{negl}(n)$.

## Proof sketch

Given a uniform SIS challenge $A \in \mathbb{Z}_q^{n \times m}$, the reduction sets $vk = A$. On each distinct random-oracle query $H(M)$, the simulator independently samples $e_M \leftarrow D_{\mathbb{Z}^m, s}$, records $(M, e_M)$, and programs $H(M) := A e_M \bmod q$. By the preimage distribution theorem for $\mathsf{SamplePre}$, the programmed oracle outputs are statistically close to uniform and answering signing queries on $M$ with $e_M$ is statistically indistinguishable from running $\mathsf{SamplePre}(A, T_A, H(M), s)$. When the forger outputs a valid fresh pair $(M^*, e^*)$ with $A e^* \equiv H(M^*) = A e_{M^*} \pmod q$ and $\|e^*\|_2 \le s \sqrt{m}$, the preimage min-entropy bound ensures $e^* \ne e_{M^*}$ with probability $1 - 2^{-\Omega(m)}$ (and automatically if $M^*$ was queried to $\mathsf{Sign}$ since strong unforgeability forbids replaying $e_{M^*}$). Thus $z = e^* - e_{M^*}$ is a nonzero vector in $\Lambda_q^\perp(A)$ with $\|z\|_2 \le 2 s \sqrt{m}$.

## Depends on

- [GPV preimage-sampleable lattice trapdoor functions](gpv-preimage-sampleable-trapdoor-function.md)
- [The short integer solution problem in the Euclidean norm](../lattice-problems/sis-euclidean-norm.md)
- [Signature schemes and (strong) unforgeability in the random oracle model](../../../signatures-and-protocols/zero-knowledge-and-sigma-protocols/sigma-protocols-and-fiat-shamir/random-oracle-signatures/rom-signature-unforgeability.md)

## Proof depends on

- [GPV preimage-sampleable lattice trapdoor functions](gpv-preimage-sampleable-trapdoor-function.md)
- [Preimage distribution and min-entropy of SamplePre](gpv-samplepre-distribution.md)
- [The short integer solution problem in the Euclidean norm](../lattice-problems/sis-euclidean-norm.md)
- [Signature schemes and (strong) unforgeability in the random oracle model](../../../signatures-and-protocols/zero-knowledge-and-sigma-protocols/sigma-protocols-and-fiat-shamir/random-oracle-signatures/rom-signature-unforgeability.md)
- [EUF-CMA security of deterministic and salted hash-and-sign signatures in the random oracle model](../../../signatures-and-protocols/zero-knowledge-and-sigma-protocols/sigma-protocols-and-fiat-shamir/random-oracle-signatures/hash-and-sign-trapdoor-signatures-rom.md)

## Sources

- C. Gentry, C. Peikert, and V. Vaikuntanathan, "Trapdoors for Hard Lattices and New Cryptographic Constructions", *STOC 2008*, Proposition 6.1 ([DOI 10.1145/1374376.1374407](https://doi.org/10.1145/1374376.1374407)).
