# Weak Fiat–Shamir (Frozen Heart) forgery attacks on algebraic proofs

If a Fiat–Shamir transcript omits the public statement $x$ or omits a prover commitment $a_j$ from every subsequent challenge on which verification depends, an adversary can fix the challenges first and solve the algebraic check backwards to forge proofs in polynomial time.

Let $\Pi_{\mathrm{FS}}$ be a Fiat–Shamir compiled non-interactive algebraic proof system (such as a Sigma protocol, Bulletproofs range proof, or PLONK polynomial-IOP proof) whose verifier checks an algebraic identity depending on public instance $x$, prover commitments $a_1, \dots, a_\mu$, challenges $r_1, \dots, r_\mu$, and responses.

**Theorem (Bernhard–Pereira–Warinschi, 2012; Dao–Miller–Wright–Grubbs, 2023).**

1. **Adaptive statement-omission attack (weak Fiat–Shamir):** Although weak Fiat–Shamir omitting $x$ can retain non-adaptive soundness for Sigma protocols (Bernhard–Pereira–Warinschi, 2012), it breaks **adaptive** soundness and knowledge soundness whenever $x$ can be solved algebraically from $(a, r, z)$: an adversary picks $(a_1, \dots, a_\mu)$ first, computes the fixed challenges $r_i = H(\mathrm{tr}_i)$ independently of $x$, and solves the verification equation for an adaptive rogue statement $x^*$. In Schnorr's proof of knowledge (where every group element has a discrete logarithm), this breaks **knowledge soundness** by forging a valid proof for $x^*$ without knowing $\log_g(x^*)$; for languages with non-members (such as Chaum–Pedersen DDH tuples or PLONK instances), it breaks adaptive **soundness** by forging a valid proof for $x^* \notin L_{\mathcal{R}}$ in a single hash evaluation.
2. **Commitment-omission attack (Frozen Heart in PLONK/Bulletproofs):** Suppose in a multi-round algebraic proof, a prover commitment $a_j$ ($1 \le j \le \mu$) enters linearly into the final verification equation $a_j \cdot f(r) = T(x^*, a_{\neq j}, r)$ with $f(r) \neq 0$, appears in no other verifier check, and is omitted from the hash input of **every** challenge $r_k$ ($1 \le k \le \mu$) on which the final verification check depends. Then for any fixed false statement $x^* \notin L_{\mathcal{R}}$, the adversary chooses all hashed messages first to fix all challenges $r_1, \dots, r_\mu$, and then solves the linear equation $a_j = f(r)^{-1} T(x^*, a_{\neq j}, r)$ to forge an accepting proof in polynomial time.

## Proof sketch

In the adaptive statement-omission case for Schnorr's proof of knowledge of $w$ with $x = g^w$ under weak challenge $c = H(A)$ (omitting $x$): pick any $A = g^k$ and any $z \in \mathbb{Z}_p$, compute $c = H(A)$ (nonzero with probability $1 - 1/p$), and set the adaptive rogue statement $x^* = (g^z A^{-1})^{c^{-1}}$; then $g^z = A (x^*)^c$ verifies with probability $1$ without the adversary knowing $\log_g(x^*)$ (and the same algebra on Chaum–Pedersen with distinct commitments $A_1 = g^k, A_2 = h^{k'}$ for $k' \neq k$ yields an invalid DDH tuple $x^* \notin L_{\mathrm{DDH}}$). In the commitment-omission case for a fixed statement $x^* \notin L_{\mathcal{R}}$, because $a_j$ never enters any hash computing any challenge $r_k$ used in verification and appears in no other check, fixing all other messages fixes the full challenge vector $r = (r_1, \dots, r_\mu)$ without circularity; setting $a_j = f(r)^{-1} T(x^*, a_{\neq j}, r)$ then satisfies the verification equation identically.

## Depends on

- [Algebraic Fiat–Shamir transcript model for multi-round proof systems](fiat-shamir-transcript-algebraic-soundness.md)
- [Security of the Fiat–Shamir transform](../../zero-knowledge-and-arguments/security-of-the-fiatshamir-transform.md)

## Proof depends on

- [Algebraic Fiat–Shamir transcript model for multi-round proof systems](fiat-shamir-transcript-algebraic-soundness.md)
- [Security of the Fiat–Shamir transform](../../zero-knowledge-and-arguments/security-of-the-fiatshamir-transform.md)

## Sources

- D. Bernhard, O. Pereira, and B. Warinschi, "How Not to Prove Yourself: Pitfalls of the Fiat–Shamir Heuristic and Applications to Helios", *ASIACRYPT 2012*, LNCS 7658, Springer, 2012, Sections 2–3 ([DOI 10.1007/978-3-642-34961-4_38](https://doi.org/10.1007/978-3-642-34961-4_38)).
- Q. Dao, J. Miller, O. Wright, and P. Grubbs, "Weak Fiat–Shamir Attacks on Modern Proof Systems", *2023 IEEE Symposium on Security and Privacy (S&P)*, IEEE, 2023, Sections III–V ([DOI 10.1109/SP46215.2023.10179408](https://doi.org/10.1109/SP46215.2023.10179408)).
