# Packed BGV and BFV bootstrapping via linear transforms and digit extraction

Combining Halevi–Shoup homomorphic slot-to-coefficient linear transforms with Chen–Han digit-extraction polynomials refreshes all $d$ CRT-packed plaintext slots of a BGV or BFV ciphertext modulo $p^r$ simultaneously.

Let $p$ be a prime, $r \ge 1$, and $e > r$ be an integer, and consider a CRT-packed BGV or BFV scheme over a cyclotomic ring $R = \mathbb{Z}[X]/(\Phi_m(X))$ packing $d$ plaintext slots over $\mathbb{Z}_{p^r}$. Given a low-modulus ciphertext $\mathrm{ct} = (c_0, c_1)$ modulus-switched to $q_0 = p^e + 1$ (in BGV, embedded into auxiliary plaintext modulus $p^{e + r}$) or $q_0 = p^e$ (in BFV, with auxiliary plaintext modulus $p^e$) encrypting packed slots $m \in R_{p^r}$, together with an encryption of the secret key $s$ under a fresh high-modulus level-$L$ key, the *packed recryption pipeline* executes:

1. (*Modulus raising and linear phase*) Lift $\mathrm{ct}$ to the top modulus $q_L$ and homomorphically evaluate the noisy inner product $u = c_0 + c_1 s$ modulo $p^{e + r}$ (BGV) or modulo $p^e$ (BFV) in the coefficient domain;

2. (*CoeffToSlot*) Apply the Halevi–Shoup homomorphic linear transformation moving the polynomial coefficients of $u$ into the $d$ CRT plaintext slots;

3. (*Slotwise lower-digit removal*) Apply Chen–Han lower-digit-removal polynomials in parallel across all $d$ slots: in BGV, remove the lowest $e$ digits ($v = e$) to extract $u_{\langle e + r - 1 .. e \rangle}$ and recover $m \pmod{p^r}$ via

    $$
    [u]_{q_0} \equiv u_{\langle r - 1 .. 0 \rangle} - u_{\langle e + r - 1 .. e \rangle} \pmod{p^r} \quad (p \text{ odd}), \qquad [u]_{q_0} \equiv u_{\langle r - 1 .. 0 \rangle} - u_{\langle e + r - 1 .. e \rangle} - u_{\langle e - 1 \rangle} \pmod{2^r} \quad (p = 2),
    $$

    with $m \equiv [u]_{q_0} \pmod{p^r}$, whenever the integer inner product $u$ satisfies $|u / q_0| + |[u]_{q_0}| \le (q_0 - 1)/2$ (Halevi–Shoup, Lemma 5.1 in Section 5.1); in BFV, strip the lowest $v = e - r$ noise digits modulo $p^e$;

4. (*SlotToCoeff*) Invert the linear transformation to restore the refreshed packed ciphertext at a higher remaining modulus budget.

**Theorem (Halevi–Shoup; Chen–Han).** Provided the leveled BGV/BFV modulus chain $q_L$ accommodates the multiplicative depth of the two linear transforms plus the Chen–Han lower-digit removal depth $e \log_2 p + \log_2(e + r)$ for BGV (respectively $(e - r)\log_2 p + \log_2 e$ for BFV) with post-refresh noise strictly below the decryption threshold, packed bootstrapping refreshes all $d$ slots simultaneously (using $O(\sqrt{d})$ Galois rotations per $E$-linear transform, plus Frobenius maps when slots are extension rings).

## Proof sketch

In BGV with $q_0 = p^e + 1$, write $u = [u]_{q_0} + q_0 K = ([u]_{q_0} + K) + p^e K$. Under the size condition $|u / q_0| + |[u]_{q_0}| \le (q_0 - 1)/2$, the number $[u]_{q_0} + K$ has absolute value at most $p^e/2$, so reducing $u \bmod p^{e + r}$ places it in the lowest $e$ base-$p$ digits and $K \bmod p^r$ in positions $e$ through $e + r - 1$, up to a borrow that for $p = 2$ is the digit $u_{\langle e - 1 \rangle}$; subtracting the upper digits cancels $K$ (Halevi–Shoup, Lemma 5.1). In BFV with $q_0 = p^e$, stripping the lowest $e - r$ digits modulo $p^e$ isolates the scaled message directly. Moving coefficients into slots via Halevi–Shoup enables SIMD digit removal, and the inverse transform restores the packed ciphertext.

## Expansion

Decompose into: (1) exact modulus-raising overflow congruence for BGV at $q_0 = p^e + 1$ modulo $p^{e + r}$ under $|u / q_0| + |[u]_{q_0}| \le (q_0 - 1)/2$, with the extra term $-u_{\langle e - 1 \rangle}$ for $p = 2$ (Halevi–Shoup, Lemma 5.1 in Section 5.1) and BFV at $q_0 = p^e$ modulo $p^e$; (2) correctness of the CoeffToSlot and SlotToCoeff inverse pair over $\mathbb{Z}_{p^{e + r}}$ (and $\mathbb{Z}_{p^e}$) via Halevi–Shoup linear transforms; (3) depth and noise-budget analysis of the combined pipeline; and (4) circular-security reduction when bootstrapping reuses a single key.

## Depends on

- [The diagonal method for a plaintext matrix times an encrypted vector](../../../../security-and-privacy/differential-privacy-and-private-ml/privacy-preserving-machine-learning/encrypted-inference/part-01/diagonal-matrix-vector-product.md)
- [Baby-step giant-step evaluation of a one-dimensional linear map](../../../../security-and-privacy/differential-privacy-and-private-ml/privacy-preserving-machine-learning/encrypted-inference/part-01/baby-step-giant-step-diagonal-product.md)
- [Chen–Han lifting polynomials for homomorphic digit extraction](chen-han-digit-extraction-polynomials.md)
- [Homomorphic addition and multiplication noise invariants in BGV and BFV](bgv-bfv-homomorphic-noise-invariants.md)
- [Bootstrapping gives leveled fully homomorphic encryption](../bootstrapping-constructions/leveled-fhe-from-bootstrapping.md)

## Proof depends on

- [The diagonal method for a plaintext matrix times an encrypted vector](../../../../security-and-privacy/differential-privacy-and-private-ml/privacy-preserving-machine-learning/encrypted-inference/part-01/diagonal-matrix-vector-product.md)
- [Baby-step giant-step evaluation of a one-dimensional linear map](../../../../security-and-privacy/differential-privacy-and-private-ml/privacy-preserving-machine-learning/encrypted-inference/part-01/baby-step-giant-step-diagonal-product.md)
- [Chen–Han lifting polynomials for homomorphic digit extraction](chen-han-digit-extraction-polynomials.md)
- [Homomorphic addition and multiplication noise invariants in BGV and BFV](bgv-bfv-homomorphic-noise-invariants.md)
- [Bootstrapping gives leveled fully homomorphic encryption](../bootstrapping-constructions/leveled-fhe-from-bootstrapping.md)

## Sources

- S. Halevi and V. Shoup, "Bootstrapping for HElib", *Journal of Cryptology* 34, 2021, Sections 5–6 ([DOI 10.1007/s00145-020-09368-7](https://doi.org/10.1007/s00145-020-09368-7)).
- H. Chen and K. Han, "Homomorphic Lower Digits Removal and Improved FHE Bootstrapping", *EUROCRYPT 2018*, LNCS 10820, Section 4 ([DOI 10.1007/978-3-319-78381-9_12](https://doi.org/10.1007/978-3-319-78381-9_12)).
