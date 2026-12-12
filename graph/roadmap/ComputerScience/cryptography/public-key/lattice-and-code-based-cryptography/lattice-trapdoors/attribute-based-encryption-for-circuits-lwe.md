# Attribute-based encryption for all circuits from LWE

Gorbunov, Vaikuntanathan and Wee constructed key-policy attribute-based encryption for all Boolean circuits of a fixed depth from learning with errors, with the modulus-to-noise ratio exponential in the depth.

**Theorem (Gorbunov–Vaikuntanathan–Wee, 2015).** Let $\lambda$ be the security parameter and let $\ell = \ell(\lambda)$ and $d = d(\lambda)$ be polynomials. There is a key-policy attribute-based encryption scheme in which ciphertexts are associated with attribute vectors $x \in \{0,1\}^\ell$ and secret keys with Boolean circuits $C : \{0,1\}^\ell \to \{0,1\}$ of depth at most $d$ built from fan-in-two gates, a key for $C$ decrypting a ciphertext for $x$ exactly when $C(x) = 0$ (with the opposite convention up to complementing the circuit), such that the scheme is selectively secure (the attribute vector of the challenge is fixed before the public parameters are generated) against adversaries making any polynomial number of key queries, assuming decision LWE in dimension $n = \mathrm{poly}(\lambda)$ with modulus-to-noise ratio $n^{O(d)} = 2^{O(d \log n)}$. Ciphertexts consist of $O(\ell)$ LWE-type samples of size $\mathrm{poly}(\lambda, d)$ each, independent of circuit size, and secret keys have size proportional to the circuit size. Since worst-case lattice problems reduce to LWE, the scheme is in particular secure if GapSVP is hard to approximate within a factor $n^{O(d)}$, by Regev's quantum reduction or Peikert's classical reduction for the corresponding moduli.

## Expansion

The construction uses two-to-one recoding: for public matrices associated with the two input wires of a gate and with its output wire, the key for the gate contains short recoding matrices that transform LWE samples relative to the input matrices, for wire values given by the attribute bits, into an LWE sample relative to the output matrix. Each application multiplies the noise by a factor $\mathrm{poly}(n)$, so after $d$ levels the noise grows by $n^{O(d)}$, which the modulus must accommodate. Security uses a simulated public key in which the challenge attribute's wires are programmed, so that the simulator can generate recoding keys for every circuit with $C(x^*) = 1$ via trapdoor sampling, while the output-wire sample for the challenge remains a fresh LWE sample.

Key unstated prerequisites needed before this node is ready for formalization:

- Key-policy attribute-based encryption and selective security with polynomially many key queries.
- Lattice trapdoors and preimage sampling for recoding matrices, and noise growth under repeated recoding.
- The direction of worst-case to average-case reductions (worst-case hardness implies LWE hardness).

## Depends on

- [Regev's quantum worst-case to average-case reduction for LWE](../../isogeny-and-lattice-foundations/worst-case-to-average-case-lattice-reductions/regev-worst-case-reduction.md)

## Proof depends on

- [Micciancio–Peikert $G$-trapdoors and tagged parity-check matrices](micciancio-peikert-trapdoor.md)
- [Regev's quantum worst-case to average-case reduction for LWE](../../isogeny-and-lattice-foundations/worst-case-to-average-case-lattice-reductions/regev-worst-case-reduction.md)

## Sources

- S. Gorbunov, V. Vaikuntanathan and H. Wee, "Attribute-Based Encryption for Circuits", J. ACM 62(6) (2015), 1–33, [https://doi.org/10.1145/2824233](https://doi.org/10.1145/2824233) (the main theorem on selectively secure ABE for depth-$d$ circuits from LWE, with the two-to-one recoding construction).
