# Oblivious transfer from trapdoor permutations

Even, Goldreich and Lempel gave a protocol for one-out-of-two oblivious transfer from trapdoor permutations; for semi-honest parties it is secure when the hard-core bit remains unpredictable even given the receiver's sampling coins.

**Theorem (Even–Goldreich–Lempel, 1985).** Let $\{f_\alpha : D_\alpha \to D_\alpha\}$ be a family of trapdoor permutations with index-and-trapdoor generator $I$, a domain sampler $S$ such that $S(\alpha; \rho)$ is uniform on $D_\alpha$ for uniform coins $\rho$, and a predicate $h$ that is enhanced hard-core: for $(\alpha, \tau) \leftarrow I(1^n)$ and uniform $\rho$, no probabilistic polynomial-time algorithm given $(\alpha, \rho)$ predicts $h(\alpha, f_\alpha^{-1}(S(\alpha; \rho)))$ with probability non-negligibly above $1/2$. In the protocol for sender inputs $b_0, b_1 \in \{0,1\}$ and receiver choice $c \in \{0,1\}$: the sender generates $(\alpha, \tau)$ and sends $\alpha$; the receiver samples $x_c = S(\alpha; \rho_c)$ and sets $y_c = f_\alpha(x_c)$, samples $y_{1-c} = S(\alpha; \rho_{1-c})$ directly, and sends $(y_0, y_1)$; the sender replies with $z_j = b_j \oplus h(\alpha, f_\alpha^{-1}(y_j))$ for $j = 0, 1$; the receiver outputs $z_c \oplus h(\alpha, x_c)$. Then the protocol privately computes one-out-of-two oblivious transfer against semi-honest adversaries: the sender's view is distributed independently of $c$, because $y_0$ and $y_1$ are independent and uniform on $D_\alpha$ in both cases (statistically close if $S$ is only statistically close to uniform), and the receiver's view, including its coins $\rho_{1-c}$, is computationally independent of $b_{1-c}$. Plain hard-core predicates, unpredictable from $y$ alone, do not suffice, since the receiver keeps $\rho_{1-c}$.

## Expansion

Receiver privacy: both strings sent by the receiver are uniform on $D_\alpha$ whatever $c$ is, since $f_\alpha$ is a permutation and $x_c$ is uniform. Sender privacy: a simulator for the receiver outputs $\alpha$, the receiver's coins, and $z_c$ computed honestly together with a uniform bit in place of $z_{1-c}$; distinguishing this from the real view means predicting $h(\alpha, f_\alpha^{-1}(S(\alpha; \rho_{1-c})))$ given $(\alpha, \rho_{1-c})$, which the enhanced hard-core property forbids. Enhanced trapdoor permutations with such predicates can be obtained, for example, from RSA, and in general the Goldreich–Levin predicate applied to an enhanced trapdoor permutation gives an enhanced hard-core predicate.

Key unstated prerequisites needed before this node is ready for formalization:

- Trapdoor permutation families with domain samplers, and the enhanced hard-core property relative to the sampler's coins.
- Simulation-based security of two-party protocols against semi-honest adversaries.
- The Goldreich–Levin hard-core predicate for enhanced trapdoor permutations.

## Depends on

- [Ideal 1-out-of-2, batched and 1-out-of-4 oblivious transfer](oblivious-transfer-functionalities.md)
- [Trapdoor permutations](../../../public-key/hardness-assumptions/trapdoor-permutations.md)

## Proof depends on

- [Trapdoor permutations](../../../public-key/hardness-assumptions/trapdoor-permutations.md)

## Sources

- S. Even, O. Goldreich and A. Lempel, "A randomized protocol for signing contracts", *Communications of the ACM* 28(6) (1985), 637–647, [https://doi.org/10.1145/3812.3818](https://doi.org/10.1145/3812.3818) (the oblivious transfer protocol from trapdoor permutations).
- O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University Press (2004), [https://doi.org/10.1017/cbo9780511721656](https://doi.org/10.1017/cbo9780511721656) (§7.3.2, the oblivious transfer protocol from enhanced trapdoor permutations and its proof of privacy).
