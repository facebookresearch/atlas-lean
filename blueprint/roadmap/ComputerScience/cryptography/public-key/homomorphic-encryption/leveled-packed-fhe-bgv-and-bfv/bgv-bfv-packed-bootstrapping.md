# Packed BGV and BFV bootstrapping via linear transforms and digit extraction

Combining Halevi–Shoup homomorphic slot-to-coefficient linear transforms with Chen–Han digit-extraction polynomials refreshes all $d$ CRT-packed plaintext slots of a BGV or BFV ciphertext modulo $p^r$ simultaneously.

Let $p$ be a prime, $r \ge 1$, and $e > r$ be an integer, and consider a CRT-packed BGV or BFV scheme over a cyclotomic ring $R = \mathbb{Z}[X]/(\Phi_m(X))$ packing $d$ plaintext slots over $\mathbb{Z}_{p^r}$. Given a low-modulus ciphertext $\mathrm{ct} = (c_0, c_1)$ modulus-switched to $q_0 = p^e + 1$ (in BGV, embedded into auxiliary plaintext modulus $p^{e + r}$) or $q_0 = p^e$ (in BFV, with auxiliary plaintext modulus $p^e$) encrypting packed slots $m \in R_{p^r}$, together with an encryption of the secret key $s$ under a fresh high-modulus level-$L$ key, the *packed recryption pipeline* executes:

1. (*Modulus raising and linear phase*) Lift $\mathrm{ct}$ to the top modulus $q_L$ and homomorphically evaluate the noisy inner product $u = c_0 + c_1 s$ modulo $p^{e + r}$ (BGV) or modulo $p^e$ (BFV) in the coefficient domain;
2. (*CoeffToSlot*) Apply the Halevi–Shoup homomorphic linear transformation moving the polynomial coefficients of $u$ into the $d$ CRT plaintext slots;
3. (*Slotwise lower-digit removal*) Apply Chen–Han lower-digit-removal polynomials in parallel across all $d$ slots: in BGV, remove the lowest $e$ digits ($v = e$) to extract $u_{\langle e + r - 1 .. e \rangle}$ and recover $m \pmod{p^r}$ via

$$
m \equiv u_{\langle r - 1 .. 0 \rangle} - u_{\langle e + r - 1 .. e \rangle} \pmod{p^r}
$$

(Halevi–Shoup Lemma 2); in BFV, strip the lowest $v = e - r$ noise digits modulo $p^e$;
4. (*SlotToCoeff*) Invert the linear transformation to restore the refreshed packed ciphertext at a higher remaining modulus budget.

**Theorem (Halevi–Shoup; Chen–Han).** Provided the leveled BGV/BFV modulus chain $q_L$ accommodates the multiplicative depth of the two linear transforms plus the Chen–Han lower-digit removal depth $e \log_2 p + \log_2(e + r)$ for BGV (respectively $(e - r)\log_2 p + \log_2 e$ for BFV) with post-refresh noise strictly below the decryption threshold, packed bootstrapping refreshes all $d$ slots simultaneously (using $O(\sqrt{d})$ Galois rotations per $E$-linear transform, plus Frobenius maps when slots are extension rings).

## Proof sketch

In BGV with $q_0 = p^e + 1$ and $u = c_0 + c_1 s = m + p^r I + (p^e + 1) K$ satisfying $|m + p^r I + K| < p^e$, reducing $u \bmod p^{e + r}$ places $m + p^r I + K$ in the lowest $e$ base-$p$ digits and $K \bmod p^r$ in positions $e$ through $e + r - 1$; subtracting the upper $r$ digits $u_{\langle e + r - 1 .. e \rangle} \equiv K \pmod{p^r}$ from $u_{\langle r - 1 .. 0 \rangle} \equiv m + K \pmod{p^r}$ cancels $K$ and recovers $m \pmod{p^r}$. In BFV with $q_0 = p^e$, stripping the lowest $e - r$ digits modulo $p^e$ isolates the scaled message directly. Moving coefficients into slots via Halevi–Shoup enables SIMD digit removal, and the inverse transform restores the packed ciphertext.

## Expansion

Decompose into: (1) exact modulus-raising overflow congruence for BGV at $q_0 = p^e + 1$ modulo $p^{e + r}$ (Halevi–Shoup Lemma 2) and BFV at $q_0 = p^e$ modulo $p^e$; (2) correctness of the CoeffToSlot and SlotToCoeff inverse pair over $\mathbb{Z}_{p^{e + r}}$ (and $\mathbb{Z}_{p^e}$) via Halevi–Shoup linear transforms; (3) depth and noise-budget analysis of the combined pipeline; and (4) circular-security reduction when bootstrapping reuses a single key.

## Depends on

- [Halevi–Shoup homomorphic linear transformations on packed ciphertexts](halevi-shoup-packed-linear-transformations.md)
- [Chen–Han lifting polynomials for homomorphic digit extraction](chen-han-digit-extraction-polynomials.md)
- [Homomorphic addition and multiplication noise invariants in BGV and BFV](bgv-bfv-homomorphic-noise-invariants.md)
- [Bootstrapping gives leveled fully homomorphic encryption](../bootstrapping-constructions/leveled-fhe-from-bootstrapping.md)

## Proof depends on

- [Halevi–Shoup homomorphic linear transformations on packed ciphertexts](halevi-shoup-packed-linear-transformations.md)
- [Chen–Han lifting polynomials for homomorphic digit extraction](chen-han-digit-extraction-polynomials.md)
- [Homomorphic addition and multiplication noise invariants in BGV and BFV](bgv-bfv-homomorphic-noise-invariants.md)
- [Bootstrapping gives leveled fully homomorphic encryption](../bootstrapping-constructions/leveled-fhe-from-bootstrapping.md)

## Sources

- S. Halevi and V. Shoup, "Bootstrapping for HElib", *Journal of Cryptology* 34, 2021, Sections 5–6 ([DOI 10.1007/s00145-020-09368-7](https://doi.org/10.1007/s00145-020-09368-7)).
- H. Chen and K. Han, "Homomorphic Lower Digits Removal and Improved FHE Bootstrapping", *EUROCRYPT 2018*, LNCS 10820, Section 4 ([DOI 10.1007/978-3-319-78381-9_12](https://doi.org/10.1007/978-3-319-78381-9_12)).
