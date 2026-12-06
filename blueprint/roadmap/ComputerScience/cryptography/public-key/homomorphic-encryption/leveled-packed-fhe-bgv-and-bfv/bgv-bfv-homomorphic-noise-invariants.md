# Homomorphic addition and multiplication noise invariants in BGV and BFV

Homomorphic addition grows BGV critical noise and BFV invariant noise additively, whereas tensor multiplication squares BGV noise before modulus switching and multiplies BFV invariant noise by a plaintext-and-key factor $O(t \delta_R^2 B_s)$.

Let $R = \mathbb{Z}[X]/(X^n + 1)$ with power-of-two $n \ge 1$ and expansion factor $\delta_R \le n$, plaintext modulus $t \ge 2$, ciphertext modulus $q > t$, and secret key $s \in R$ with $\|s\|_\infty \le B_s$.

1. (*BGV critical quantity*) Write $[c_0 + c_1 s]_q = m + t e$ with $\|m\|_\infty \le t/2$ and critical quantity $v = m + t e$ of norm $\|v\|_\infty \le E$. For two ciphertexts with bounds $E_1, E_2$:

    $$
    E_{\mathrm{add}} \le E_1 + E_2, \qquad E_{\mathrm{mult,pre}} \le \delta_R E_1 E_2.
    $$

    Applying gadget relinearization adds at most $t \ell \delta_R T B_e$, and modulus switching from $q_j$ to $q_{j-1}$ scales the critical quantity by $q_{j-1}/q_j$ plus $t(1 + \delta_R B_s)$.

2. (*BFV invariant noise*) For two BFV ciphertexts encrypting $m_1, m_2 \in R_t$ with invariant noises $v_1, v_2$ satisfying $\|v_i\|_\infty \le V_i < 1/2$, homomorphic addition gives $V_{\mathrm{add}} \le V_1 + V_2$, while tensor multiplication scaled by $t/q$ and rounded before relinearization satisfies

    $$
    V_{\mathrm{mult}} \le \delta_R t (V_1 + V_2)\!\left(\frac{1}{2} + \delta_R B_s\right) + \delta_R V_1 V_2 + \frac{t}{2 q}\bigl(1 + \delta_R B_s + \delta_R^2 B_s^2\bigr),
    $$

    preserving decryption correctness as long as the invariant noise norm stays strictly below $1/2$.

## Proof sketch

In BGV, adding two ciphertexts adds their phase expressions modulo $q$, while tensoring multiplies $(c_0 + c_1 s)(c_0' + c_1' s) = (m + t e)(m' + t e') \pmod q$, whose infinity norm in $R$ is at most $\delta_R E_1 E_2$ whenever $\delta_R E_1 E_2 < q/2$ avoids wraparound modulo $q$. In BFV, write $c_i(s) = \Delta m_i + \frac{q}{t} v_i + q K_i$ with $\Delta = \lfloor q/t \rfloor$ and $\|K_i\|_\infty \le \frac{1}{2}(1 + \delta_R B_s)$; expanding $\frac{t}{q} c_1(s) c_2(s)$ and bounding the cross terms $t K_i v_j$ (yielding $\delta_R t V_j (1/2 + \delta_R B_s)$) together with the product term $\delta_R V_1 V_2$ and rounding error gives the stated bound on $V_{\mathrm{mult}}$.

## Depends on

- [BGV and BFV ring ciphertexts](bgv-bfv-ciphertexts.md)
- [Noise management along a BGV modulus chain](bgv-modulus-chain.md)
- [Invariant noise of a BFV ciphertext](bfv-invariant-noise.md)
- [Relinearization by gadget key switching](relinearization.md)

## Proof depends on

- [BGV and BFV ring ciphertexts](bgv-bfv-ciphertexts.md)
- [Noise management along a BGV modulus chain](bgv-modulus-chain.md)
- [Invariant noise of a BFV ciphertext](bfv-invariant-noise.md)
- [Relinearization by gadget key switching](relinearization.md)

## Sources

- Z. Brakerski, C. Gentry, and V. Vaikuntanathan, "(Leveled) Fully Homomorphic Encryption without Bootstrapping", *ACM Transactions on Computation Theory* 6(3), 2014, Lemma 4 ([DOI 10.1145/2633600](https://doi.org/10.1145/2633600)).
- Z. Brakerski, "Fully Homomorphic Encryption without Modulus Switching from Classical GapSVP", *CRYPTO 2012*, LNCS 7417 ([DOI 10.1007/978-3-642-32009-5_50](https://doi.org/10.1007/978-3-642-32009-5_50)).
- A. Kim, Y. Polyakov, and V. Zucca, "Revisiting Homomorphic Encryption Schemes for Finite Fields", *ASIACRYPT 2021*, LNCS 13092, Section 3 ([DOI 10.1007/978-3-030-92078-4_21](https://doi.org/10.1007/978-3-030-92078-4_21)).
