# Affine evaluation on encrypted vectors

Let $R$ be a finite ring and $n\ge 1$ an integer. A public-key encryption scheme with plaintext space $R^n$ supports the affine evaluation required for linear-layer preprocessing if it has a public ciphertext algorithm $\mathrm{Eval}$ with the following property. For every generated key pair $(pk,sk)$, every column vector $r\in R^n$, every ciphertext $c$ produced by $\mathrm{Enc}(pk,r)$, every matrix $M\in R^{n\times n}$, and every column vector $s\in R^n$, the algorithm takes $(pk,c,M,s)$ and each ciphertext it returns satisfies

$$
\mathrm{Dec}(sk,\mathrm{Eval}(pk,c,M,s))=Mr-s.
$$

Here $(Mr)_j=\sum_{k=1}^n M_{jk}r_k$ for $1\le j\le n$, and subtraction is coordinatewise. This condition specifies the decrypted result only. Delphi’s §3 and footnote 1 describe evaluation on two ciphertexts encrypting scalar messages $m_1,m_2\in R$, with $L(m_1,m_2)=am_1+m_2$ for $a\in R$. The vector condition above states what §4.1, steps 3–4 and Figure 3, require of preprocessing; it is not a consequence asserted for the scalar interface in §3.

## Depends on

- [Scheme](../../public-key/homomorphic-encryption/scheme.md)

## Proof depends on

None.

## Sources

- Pratyush Mishra, Ryan Lehmkuhl, Akshayaram Srinivasan, Wenting Zheng, and Raluca Ada Popa, "Delphi: A Cryptographic Inference Service for Neural Networks", 29th USENIX Security Symposium (2020), proceedings version, https://files.usenix.org/s3fs-public/cdn/sec20-mishra_0.pdf, §3, pp. 2508–2509, including footnote 1; §4.1, steps 3–4 and Figure 3, p. 2510.
