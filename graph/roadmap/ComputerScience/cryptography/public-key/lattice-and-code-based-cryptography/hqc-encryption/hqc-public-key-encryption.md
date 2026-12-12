# HQC public-key encryption

The HQC public-key encryption scheme works in the ring $\mathbb{F}_2[X]/(X^n - 1)$ for a prime $n$. Its public key is $(h, x + hy)$ for a uniform $h$ and sparse $x, y$, and it encrypts a message by adding sparse noise to a codeword of a public concatenated code.

Let $n$ be a prime, and identify $\mathcal{R} = \mathbb{F}_2[X]/(X^n - 1)$ with $\mathbb{F}_2^n$ by an additive bijection under which multiplication by $h$ becomes multiplication by the circulant matrix of $h$ (a [cyclic model](cyclic-model.md)). Let $w, w_r, w_e \le n$ be weights for which $\mathbb{F}_2^n$ has vectors of those Hamming weights. Let $\mathcal{C}$ be a [public code](public-code.md): the concatenation of an outer Reed–Solomon code of length $n_1$ over a finite field with an inner, possibly repeated, Reed–Muller code of length $n_2$, where $n_1 n_2 \le n$, given by a generator matrix $\mathbf{G}$ with $k$ rows and a decoder. For $v \in \mathbb{F}_2^n$ let $\mathrm{trunc}(v) \in \mathbb{F}_2^{n_1 n_2}$ be its first $n_1 n_2$ coordinates, and let $\mathrm{parity}(v) \in \mathbb{F}_2$ be the sum of its coordinates. A word of length $n_1 n_2$ is padded with zeros to length $n$ wherever it is added to a vector of $\mathbb{F}_2^n$.

An *HQC-PKE specification* for these data is a [public-key encryption scheme](../../../security-games/generic-security-games/pkescheme.md) with messages $m \in \mathbb{F}_2^k$, public keys $(h, s) \in \mathcal{R}^2$, secret keys $y \in \mathcal{R}$ and ciphertexts $(u, v) \in \mathcal{R} \times \mathbb{F}_2^{n_1 n_2}$, such that:

1. key generation draws $h$ uniformly from $\mathcal{R}$ and $x$ and $y$ uniformly among the vectors of weight $w$, all independently, and outputs the public key $(h, s)$ with $s = x + hy$ and the secret key $y$;
2. encryption of $m$ under $(h, s)$ draws $r_1, r_2$ uniformly among the vectors of weight $w_r$ and $e$ uniformly among the vectors of weight $w_e$, all independently, and outputs

    $$
    u = r_1 + h r_2, \qquad v = \mathrm{trunc}\bigl(m\mathbf{G} + s r_2 + e\bigr);
    $$

3. decryption of $(u, v)$ with $y$ applies the decoder of $\mathcal{C}$ to $v - \mathrm{trunc}(u y)$;

together with proofs of the following identities:

4. for all $h, x, y, r_1, r_2, e \in \mathcal{R}$ and all $m$, with $s = x + hy$ and $(u, v)$ as in item 2, $v - \mathrm{trunc}(u y) = m\mathbf{G} + \mathrm{trunc}(x r_2 - r_1 y + e)$;
5. if moreover $x, y$ have weight $w$, $r_1, r_2$ weight $w_r$ and $e$ weight $w_e$, then $\mathrm{parity}(s) = w\,(1 + \mathrm{parity}(h))$, $\mathrm{parity}(r_1 + h r_2) = w_r\,(1 + \mathrm{parity}(h))$ and $\mathrm{parity}(s r_2 + e) = \mathrm{parity}(s)\, w_r + w_e$ in $\mathbb{F}_2$.

## Remarks

The security assumptions are on the page of [families of HQC-PKE specifications](family.md), indexed by a security parameter. They require the two-block syndrome distribution $(h, x + hy)$ and a three-block one to be computationally indistinguishable from uniform distributions of the same parities.

## Sources

- Philippe Gaborit et al., "Hamming Quasi-Cyclic (HQC)", Version 5.1, November 9, 2026, <https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf>: Section 3.6, HQC-PKE (HQC-PKE.Keygen, HQC-PKE.Encrypt, HQC-PKE.Decrypt and the correctness paragraph), pp. 38–40.
