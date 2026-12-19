# Type-0 security of encryption schemes

Let $\Pi = (\mathcal K, \mathcal E, \mathcal D)$ be an [encryption scheme](encryption-schemes-with-a-security-parameter.md), $\eta$ a security parameter and $A$ an adversary with access to two oracles. Write $\mathcal E_k(\cdot)$ for the oracle that, on a query $m \in \mathrm{String}$, returns a fresh sample of $\mathcal E_k(m)$, and $\mathcal E_k(0)$ for the oracle that ignores its query and returns a fresh sample of $\mathcal E_k(0)$; each answer uses new, independent coins, while the key stays fixed. The *type-0 advantage* of $A$ is

$$\mathrm{Adv}^0_{\Pi[\eta]}(A) = \Pr\left[k, k' \leftarrow \mathcal K(\eta) : A^{\mathcal E_k(\cdot),\, \mathcal E_{k'}(\cdot)}(\eta) = 1\right] - \Pr\left[k \leftarrow \mathcal K(\eta) : A^{\mathcal E_k(0),\, \mathcal E_k(0)}(\eta) = 1\right],$$

where in the first experiment the keys $k$ and $k'$ are drawn independently and $A$ queries one oracle encrypting under $k$ and one encrypting under $k'$, and in the second a single key $k$ is drawn and both oracles answer every query with an encryption of the fixed plaintext $0$ under $k$. The advantage is this signed difference, with no absolute value. The scheme $\Pi$ is *type-0 secure* if, for every probabilistic polynomial-time adversary $A$, the function $\eta \mapsto \mathrm{Adv}^0_{\Pi[\eta]}(A)$ is negligible: for every real $c > 0$ there is $\eta_c$ such that $\mathrm{Adv}^0_{\Pi[\eta]}(A) \le \eta^{-c}$ for all $\eta \ge \eta_c$.

## Depends on

- [Symmetric encryption schemes with a security parameter](encryption-schemes-with-a-security-parameter.md)
- [Negligible functions](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/negligible.md) (stated there for rational values and natural exponents)
- [Probabilistic polynomial-time Turing machines](../../security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md) (here the adversary also queries two oracles)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Section 4.2 (pp. 12–14) classifies schemes by whether ciphertexts conceal repetitions of plaintexts, which key was used and the length of the plaintext, and numbers the eight combinations type-0 to type-7, type-0 concealing all three; conventional security in the sense of Goldwasser and Micali is type-3 there. The same section (p. 14) observes that a type-$n$ secure scheme can be modified into another type-$n$ secure scheme that becomes completely insecure once the adversary sees an encryption of a key under itself, and that, for probabilistic encryption, it knows no example of such a failure for cycles of length greater than one, although the hybrid arguments it uses do not work in their presence. Section 4.3 (pp. 15–16) states without proof that allowing more than two oracles, or replacing $\mathcal E_{k'}(\cdot)$ by $\mathcal E_{k'}(0)$ in the first experiment, gives equivalent definitions, and defines type-1 and type-3 security (Definitions 2 and 3). Section 4.4 (pp. 16–18) sketches why CBC and CTR modes built from a good block cipher are type-1 secure, omitting part of the proof, and states that encoding a finite message space into strings of one fixed length turns a type-1 secure scheme into a type-0 secure one.

Other pages state related notions: [negligible advantage](../../security-games/asymptotic-security/negligible-adv.md).

## Sources

- M. Abadi and P. Rogaway, "Reconciling two views of cryptography (the computational soundness of formal encryption)", draft of the full paper dated 25 July 2000, <https://web.cs.ucdavis.edu/~rogaway/papers/equiv.pdf>: Section 4.1, p. 12 (negligible functions); Section 4.3, Definition 1 and the explanation after it, pp. 14–15 (type-0 security).
- M. Abadi and P. Rogaway, "Reconciling two views of cryptography (the computational soundness of formal encryption)", *Journal of Cryptology* 15(2):103–127, 2002 (not read; unverified).
