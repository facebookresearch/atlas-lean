# Homomorphic addition and multiplication noise invariants in BGV and BFV

In BGV, adding two ciphertexts at most doubles their noise bound, tensoring squares it up to the ring's expansion factor, and modulus switching scales it down by the ratio of the moduli plus a key-dependent term; in textbook BFV, multiplication grows the noise by a factor of order $t \delta_R (4 + \delta_R B_{\mathrm{key}})$.

1. (*BGV*; Brakerski–Gentry–Vaikuntanathan, full version, Lemmas 4, 6 and 7.) Let $c_1, c_2$ be ciphertexts under a key $s$ for modulus $q$ with $\|[\langle c_i, s \rangle]_q\| \le B$, and let $\gamma_R$ be the expansion factor of the ring $R$, of degree $d$.
   - The sum has noise of length at most $2B$, and the tensored ciphertext under $s \otimes s$ has noise of length at most $\gamma_R B^2$; each decrypts correctly while that bound is below $q/2$.
   - (*Modulus switching*) Let $q > p > r$ with $q \equiv p \equiv 1 \pmod r$, where $r$ is the plaintext modulus, and let $c' = \mathrm{Scale}(c, q, p, r)$. If $\|[\langle c, s \rangle]_q\| < q/2 - (q/p) \cdot (r/2) \cdot \sqrt{d} \cdot \gamma_R \cdot \ell_1(s)$, then $[\langle c', s \rangle]_p \equiv [\langle c, s \rangle]_q \pmod r$ and

     $$
     \|[\langle c', s \rangle]_p\| < (p/q) \cdot \|[\langle c, s \rangle]_q\| + (r/2) \cdot \sqrt{d} \cdot \gamma_R \cdot \ell_1(s).
     $$

2. (*Textbook BFV*; Kim–Polyakov–Zucca, Section 2.2, Eq. (4).) Let $R = \mathbb{Z}[X]/(X^n + 1)$ with expansion factor $\delta_R$, plaintext modulus $t$, ciphertext modulus $Q$, $\Delta = \lfloor Q/t \rfloor$, $r_t(Q) = Q \bmod t$, and a secret key of norm at most $B_{\mathrm{key}}$. Write $c_0 + c_1 s \equiv \Delta [m]_t + v \pmod Q$, and similarly with $m', v'$. Tensoring the two ciphertexts, scaling by $t/Q$ and rounding gives an encryption of $[m m']_t$ with noise

   $$
   \|v_{\mathrm{mult}}\|_\infty \le \frac{\delta_R t}{2} \Bigl( \frac{2 \|v\|_\infty \|v'\|_\infty}{Q} + (4 + \delta_R B_{\mathrm{key}}) (\|v\|_\infty + \|v'\|_\infty) + r_t(Q) (\delta_R B_{\mathrm{key}} + 5) \Bigr) + \frac{1 + \delta_R B_{\mathrm{key}} + \delta_R^2 B_{\mathrm{key}}^2}{2},
   $$

   before relinearization.

## Proof sketch

In BGV, the noise of a sum is the sum of the noises, and the noise of a tensored ciphertext is the product of the noises, whose length is at most $\gamma_R B^2$. Modulus switching rescales $c$ by $p/q$ and rounds to a vector congruent to $c$ modulo $r$; the rounding error contributes the term in $\ell_1(s)$. In BFV, expanding the tensor product of $\Delta [m]_t + v + Q k$ and $\Delta [m']_t + v' + Q k'$, with $\|k\|_\infty, \|k'\|_\infty \le (\delta_R B_{\mathrm{key}} + 3)/2$, and then scaling by $t/Q$ and rounding, gives the stated bound.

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

- Z. Brakerski, C. Gentry, and V. Vaikuntanathan, "(Leveled) Fully Homomorphic Encryption without Bootstrapping", *ACM Transactions on Computation Theory* 6(3), 2014 ([DOI 10.1145/2633600](https://doi.org/10.1145/2633600)); full version, IACR ePrint 2011/277, Lemma 4 (modulus switching) and Lemmas 6 and 7 (addition and tensoring).
- Z. Brakerski, "Fully Homomorphic Encryption without Modulus Switching from Classical GapSVP", *CRYPTO 2012*, LNCS 7417 ([DOI 10.1007/978-3-642-32009-5_50](https://doi.org/10.1007/978-3-642-32009-5_50)).
- A. Kim, Y. Polyakov, and V. Zucca, "Revisiting Homomorphic Encryption Schemes for Finite Fields", *ASIACRYPT 2021*, LNCS 13092 ([DOI 10.1007/978-3-030-92078-4_21](https://doi.org/10.1007/978-3-030-92078-4_21)); full version, IACR ePrint 2021/204, Section 2.2, Eq. (4) (textbook BFV multiplication).
