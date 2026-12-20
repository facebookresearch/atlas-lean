# QC-MDPC McEliece and BIKE key encapsulation mechanism

QC-MDPC McEliece and BIKE instantiate Niederreiter/McEliece key encapsulation over the polynomial ring $\mathcal{R} = \mathbb{F}_2[X]/(X^r - 1)$ with secret sparse polynomials $(h_0, h_1)$ of weight $d = w/2$ and public key $h = h_1 h_0^{-1} \in \mathcal{R}$.

Let $r$ be a prime such that $X^r - 1$ factors as $(X - 1)\,\Phi_r(X)$ with $\Phi_r(X)$ irreducible over $\mathbb{F}_2$, let $\mathcal{R} = \mathbb{F}_2[X]/(X^r - 1)$, and fix even row weight $w = 2d$ (with $d$ odd) and error weight $t$.

The **BIKE (Bit Flipping Key Encapsulation)** / **QC-MDPC Niederreiter** scheme consists of:

1. **Key generation:** Sample $(h_0, h_1) \in \mathcal{R}^2$ uniformly with Hamming weights $|h_0| = |h_1| = d$ (odd, hence invertible in $\mathcal{R}$), set the secret key to $(h_0, h_1)$ (along with a uniform rejection seed $\sigma$), and publish the single polynomial $h = h_1 h_0^{-1} \in \mathcal{R}$ (public key size $r$ bits, vs. $O(n^2)$ for Classic McEliece).
2. **Encapsulation (Fujisaki–Okamoto transformed):** Sample a random message $m$, derive a weight-$t$ error pair $(e_0, e_1) = H(m) \in \mathcal{R}^2$ with $|e_0| + |e_1| = t$, compute the syndrome ciphertext

$$
c_0 = e_0 + e_1 h \in \mathcal{R}, \qquad c_1 = m \oplus L(e_0, e_1),
$$

and output shared key $K = \mathrm{KDF}(m, c_0, c_1)$.
3. **Decapsulation:** Compute the private syndrome $s = c_0 h_0 = e_0 h_0 + e_1 h_1 \in \mathcal{R}$, run a bounded-iteration bit-flipping decoder to recover $(e_0', e_1')$, verify $|e_0'| + |e_1'| = t$ and $H(c_1 \oplus L(e_0', e_1')) = (e_0', e_1')$, and output $K$ (or an implicit pseudorandom rejection key on decoding failure).

IND-CPA security reduces to the **Quasi-Cyclic Syndrome Decoding (QCSD)** and **Quasi-Cyclic Codeword Finding (QCCF)** problems, while IND-CCA security under the Fujisaki–Okamoto transform requires a negligible decoding failure rate (DFR $\le 2^{-\lambda}$).

## Depends on

- [Moderate-density parity-check (MDPC) and QC-MDPC codes](mdpc-and-qc-mdpc-codes.md)
- [McEliece public-key encryption scheme](../../public-key/lattice-and-code-based-cryptography/code-and-lattice-based-schemes/mceliece-and-information-set-decoding/mceliece-public-key-encryption.md)

## Proof depends on

None.

## Sources

- R. Misoczki, J.-P. Tillich, N. Sendrier, and P. S. L. M. Barreto, "MDPC-McEliece: new McEliece variants from moderate density parity-check codes", in *IEEE ISIT 2013*, pp. 2069–2073, [doi:10.1109/ISIT.2013.6620590](https://doi.org/10.1109/ISIT.2013.6620590), Section III.
- N. Aragon, P. S. L. M. Barreto, S. Bettaieb, L. Bidoux, O. Blazy, J.-C. Deneuville, P. Gaborit, S. Gueron, T. Güneysu, C. Aguilar Melchor, R. Misoczki, E. Persichetti, N. Sendrier, J.-P. Tillich, V. Vasseur, and G. Zémor, "BIKE: Bit Flipping Key Encapsulation", *NIST Post-Quantum Cryptography Standardization Round 4 Specification* (v5.1, 2022), [https://bikesuite.org](https://bikesuite.org).
