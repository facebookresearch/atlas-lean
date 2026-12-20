# The generic linear Sigma protocol

Fix a prime $q$, a finite $\mathbb{Z}_q$-vector space $V$ and a $\mathbb{Z}_q$-vector space $W$ (e.g. powers of a group of order $q$). For a $\mathbb{Z}_q$-linear map $\psi_y : V \to W$ depending on the statement and a target $w_y \in W$, the relation is $\mathcal{R} = \{(x, y) : \psi_y(x) = w_y\}$. The prover sends $t = \psi_y(r)$ for uniform $r \in V$; on challenge $c \in \mathbb{Z}_q$ it answers $z = r + c\,x$; the verifier checks $\psi_y(z) = t + c\, w_y$. Schnorr's protocol ($\psi(x) = x g$), Okamoto's protocol ($\psi(x_1, x_2) = x_1 g + x_2 h$), and the Chaum–Pedersen protocol for equal discrete logarithms ($\psi(x) = (x g, x h)$) are instances.

## Remarks

**The source's version.** Boneh and Shoup state the protocol for linear relations among group elements, in a cyclic group $\mathbb{G}$ of prime order $q$ with generator $g \in \mathbb{G}$ (Section 19.5.3). For a class $\mathcal F$ of formulas (19.13), the relation is $\mathcal R := \{((\alpha_1,\ldots,\alpha_n),\phi) \in \mathbb{Z}_q^n \times \mathcal F : \phi(\alpha_1,\ldots,\alpha_n) = \mathrm{true}\}$ ((19.14)), and the prover begins by drawing $\alpha_{tj} \overset{\mathrm R}{\leftarrow} \mathbb{Z}_q$ for $j = 1,\ldots,n$ (Figure 19.8, "The generic linear protocol"). Their next section recasts every Sigma protocol given so far, the general linear one included, in terms of a group homomorphism $\psi : \mathbb{H}_1 \to \mathbb{H}_2$ between two finite abelian groups of known order (Section 19.5.4).

## Depends on

- [A Sigma protocol](../../zero-knowledge-proofs/sigma-protocol.md)
- [The Schnorr identification protocol as a Sigma protocol](../../zero-knowledge-proofs/schnorr-sigma-protocol.md)

## Sources

- Dan Boneh and Victor Shoup, "A Graduate Course in Applied Cryptography", Version 0.6, 2023, Section 19.5.3 ((19.13), (19.14) and Figure 19.8) and Section 19.5.4, <https://toc.cryptobook.us/book.pdf>.
- Claus-Peter Schnorr, "Efficient Signature Generation by Smart Cards", Journal of Cryptology, 1991.
