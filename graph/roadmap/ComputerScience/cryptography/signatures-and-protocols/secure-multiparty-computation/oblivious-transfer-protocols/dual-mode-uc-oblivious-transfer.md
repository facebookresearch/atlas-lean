# Dual-mode cryptosystems and composable oblivious transfer

Peikert, Vaikuntanathan and Waters introduced dual-mode cryptosystems, built them from DDH, quadratic residuosity and LWE, and obtained efficient two-message oblivious transfer that is universally composable.

**Theorem (Peikert–Vaikuntanathan–Waters, 2008).** A dual-mode cryptosystem is a public-key encryption scheme with a common reference string generated in one of two computationally indistinguishable modes: in messy mode, every public key (even maliciously generated) has a branch on which ciphertexts statistically hide the message, and a trapdoor identifies that branch; in decryption mode, a trapdoor allows generating a public key together with secret keys for both branches. (a) Dual-mode cryptosystems exist under the decisional Diffie–Hellman assumption, the quadratic residuosity assumption, and the learning-with-errors assumption. (b) Any dual-mode cryptosystem yields a two-message $1$-out-of-$2$ oblivious transfer protocol that universally composably realizes the multi-session oblivious transfer functionality against static malicious adversaries in the common reference string model, with a single reference string reusable across all sessions.

## Expansion

In the protocol, the receiver generates a public key for branch $\sigma$ and the sender encrypts $m_0$ under branch $0$ and $m_1$ under branch $1$. In messy mode the simulator extracts the receiver's choice from the messy-branch trapdoor and the hidden message is statistically protected; in decryption mode the simulator generates keys for both branches and extracts both messages from a malicious sender. Indistinguishability of the modes lets the proof switch between them.

Key unstated prerequisites needed before this node is ready for formalization:

- Universal composability and the common reference string model.
- The DDH, quadratic residuosity and LWE assumptions.
- The ideal oblivious transfer functionality.

## Depends on

- [Ideal 1-out-of-2, batched and 1-out-of-4 oblivious transfer](oblivious-transfer-functionalities.md)
- [Universal composition theorem](../universal-composition-theorem.md)

## Proof depends on

- [Universal composition theorem](../universal-composition-theorem.md)

## Sources

- C. Peikert, V. Vaikuntanathan and B. Waters, "A Framework for Efficient and Composable Oblivious Transfer", Advances in Cryptology – CRYPTO 2008, LNCS 5157, 554–571, [https://doi.org/10.1007/978-3-540-85174-5_31](https://doi.org/10.1007/978-3-540-85174-5_31) (main theorems on dual-mode cryptosystems and the oblivious transfer protocol).
