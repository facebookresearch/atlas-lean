# Lattice-based identity-based encryption from preimage sampling

Gentry, Peikert and Vaikuntanathan built identity-based encryption in the random oracle model from learning with errors, using preimage-sampleable trapdoor functions to extract decryption keys for a dual version of Regev's cryptosystem.

**Theorem (Gentry–Peikert–Vaikuntanathan, 2008).** Let $n$ be the security parameter, $q$ a modulus, $m \ge 2 n \lg q$, and $\chi = \bar\Psi_\alpha$ the discretized Gaussian error distribution on $\mathbb{Z}_q$. In the dual cryptosystem with Gaussian parameter $r \ge \omega(\sqrt{\log m})$ and a shared uniform $A \in \mathbb{Z}_q^{n \times m}$, a secret key is $e \sim D_{\mathbb{Z}^m, r}$ with public key $u = A e$; a bit $b$ is encrypted as $(p, c) = (A^{\top} s + x, u^{\top} s + x' + b \lfloor q/2 \rfloor)$ with $s$ uniform, $x \sim \chi^m$ and $x' \sim \chi$, and decrypted by testing whether $c - e^{\top} p$ is closer to $0$ or to $\lfloor q/2 \rfloor$. (a) If $q \ge 5 r (m+1)$ and $\alpha \le 1/(r \sqrt{m+1} \cdot \omega(\sqrt{\log n}))$, the dual cryptosystem decrypts correctly with overwhelming probability and is CPA-secure and anonymous under the hardness of $\mathrm{LWE}_{q,\chi}$; for all but a negligible fraction of $A$, public keys are statistically close to uniform on $\mathbb{Z}_q^n$. (b) In the IBE, setup generates $A$ with a trapdoor $T$ for $\Lambda^\perp(A)$ of Gram–Schmidt norm at most $L$, a random oracle $H : \{0,1\}^* \to \mathbb{Z}_q^n$ maps identities to dual public keys, and the parameter is $r \ge L \cdot \omega(\sqrt{\log m})$, subject to the constraints of (a). Extraction for $\mathrm{id}$ returns the key stored for $\mathrm{id}$ if one exists and otherwise samples $e$ from $D_{\Lambda^{H(\mathrm{id})}(A), r}$, the discrete Gaussian on the coset $\{e : A e = H(\mathrm{id})\}$, using $T$, and stores it; the stored state can be replaced by coins derived from a pseudorandom function of $\mathrm{id}$, so every identity always gets the same key. Encryption to $\mathrm{id}$ is dual encryption under $u = H(\mathrm{id})$. In the IND-ID-CPA game the adversary adaptively makes key-extraction and hash queries and chooses a challenge identity $\mathrm{id}^*$ adaptively; it may not request the key for $\mathrm{id}^*$ at any time, before or after the challenge. Let $Q \ge 1$ be an upper bound on the number of distinct identities at which $H$ is evaluated during the game, counting the adversary's hash queries, the evaluations made by the extraction oracle, and the evaluation at $\mathrm{id}^*$ made to form the challenge (so $Q \ge 1$ even if the adversary makes no explicit hash query). Then an adversary that distinguishes the challenge ciphertext (an encryption of a chosen bit under $\mathrm{id}^*$) from a uniformly random pair with advantage $\varepsilon$ yields an adversary distinguishing dual-cryptosystem ciphertexts from uniform with advantage negligibly close to $\varepsilon/Q$. Hence the IBE is IND-ID-CPA secure, with ciphertexts pseudorandom, under the hardness of $\mathrm{LWE}_{q,\chi}$. Anonymity follows because pseudorandom ciphertexts do not depend on the identity: distinguishing encryptions under two identities of the adversary's choice has advantage at most the sum of the two pseudorandomness advantages, each bounded as above.

## Expansion

Correctness of the dual scheme: $c - e^{\top} p = x' - e^{\top} x + b \lfloor q/2 \rfloor$, and the error $x' - e^{\top} x$ has magnitude at most $q/5$ with overwhelming probability under the bounds on $q$ and $\alpha$. Security: for almost all $A$, $u = A e$ is statistically close to uniform, so the view consists of $m+1$ LWE samples. For the IBE, the reduction forces the oracle evaluation at the challenge identity (so the challenge is among the at most $Q$ distinct evaluated identities), guesses which of these $Q$ identities is the challenge identity, programs it to the dual public key it is attacking, and answers the other hash queries by generating fresh dual key pairs $(u_j, e_j)$, so it can answer extraction queries for them; this is a faithful simulation because trapdoor-sampled keys are statistically close to dual keys for uniformly random $u$. Fixing one key per identity prevents an adversary from obtaining two short preimages of the same syndrome, whose difference would be a short vector in $\Lambda^\perp(A)$ outside the simulator's control.

Key unstated prerequisites needed before this node is ready for formalization:

- Discrete Gaussians on lattice cosets and preimage sampling with a trapdoor of Gram–Schmidt norm $L$.
- Decision LWE with discretized Gaussian error and the dual Regev cryptosystem with its correctness bound.
- Adaptive IND-ID-CPA security in the random oracle model and programming of the random oracle.

## Depends on

- [GPV preimage-sampleable lattice trapdoor functions](gpv-preimage-sampleable-trapdoor-function.md)
- [Identity-based encryption and its security notions](../../chosen-ciphertext-security/public-key-encryption-notions-and-relations/identity-based-encryption.md)

## Proof depends on

- [GPV preimage-sampleable lattice trapdoor functions](gpv-preimage-sampleable-trapdoor-function.md)

## Sources

- C. Gentry, C. Peikert and V. Vaikuntanathan, "Trapdoors for hard lattices and new cryptographic constructions", Proc. 40th ACM STOC (2008), 197–206, [https://doi.org/10.1145/1374376.1374407](https://doi.org/10.1145/1374376.1374407) (Theorem 7.1 (dual cryptosystem) and §7.2 with Theorem 7.2 (IBE), numbered as in the full version).
