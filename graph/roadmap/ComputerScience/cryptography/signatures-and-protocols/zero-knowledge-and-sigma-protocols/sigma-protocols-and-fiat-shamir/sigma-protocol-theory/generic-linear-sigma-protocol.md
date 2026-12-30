# The generic linear Sigma protocol

For a linear map $\psi_y$ between vector spaces over $\mathbb{Z}_q$ and a target $w_y$, the generic linear Sigma protocol proves knowledge of a preimage $x$ of $w_y$: the prover commits to $\psi_y(r)$, answers a challenge $c$ with $r + c x$, and the verifier checks $\psi_y(z) = t + c\,w_y$.

**Definition.** Let $q$ be prime, $V$ a finite $\mathbb{Z}_q$-vector space, $W$ a $\mathbb{Z}_q$-vector space with decidable equality and $Y$ a set of statements. Fix, for each $y \in Y$, a $\mathbb{Z}_q$-linear map $\psi_y : V \to W$ and a target $w_y \in W$. The *generic linear Sigma protocol* is the [Sigma protocol](../../zero-knowledge-proofs/sigma-protocol.md) with statements in $Y$, witnesses, prover coins and responses in $V$, commitments in $W$ and challenges in $\mathbb{Z}_q$, given by:

- the relation: $x \in V$ is a witness for $y$ when $\psi_y(x) = w_y$;
- the commitment for statement $y$, witness $x$ and coins $r \in V$: $t = \psi_y(r)$;
- the response to the challenge $c \in \mathbb{Z}_q$: $z = r + c\,x$;
- the verifier: it accepts $(t, c, z)$ for $y$ exactly when $\psi_y(z) = t + c\,w_y$.

Under the [transcript distribution](../../zero-knowledge-proofs/transcript.md), the coins and the challenge are independent and uniform on $V$ and on all of $\mathbb{Z}_q$.

## Remarks

The source's claims beyond the statement above.

- Boneh and Shoup state the protocol for linear relations among group elements, in a cyclic group $\mathbb{G}$ of prime order $q$ with generator $g \in \mathbb{G}$ (Section 19.5.3). For a class $\mathcal F$ of formulas (19.13), the relation is $\mathcal R := \{((\alpha_1,\ldots,\alpha_n),\phi) \in \mathbb{Z}_q^n \times \mathcal F : \phi(\alpha_1,\ldots,\alpha_n) = \mathrm{true}\}$ ((19.14)), and the prover begins by drawing $\alpha_{tj} \overset{\mathrm R}{\leftarrow} \mathbb{Z}_q$ for $j = 1,\ldots,n$ (Figure 19.8, "The generic linear protocol"). Their next section recasts every Sigma protocol given so far, the general linear one included, in terms of a group homomorphism $\psi : \mathbb{H}_1 \to \mathbb{H}_2$ between two finite abelian groups of known order (Section 19.5.4).
- They present the protocol as a common generalisation of the Schnorr, Okamoto and Chaum–Pedersen protocols, each of which is a special case of it, and they draw challenges from a subset $\mathcal{C}$ of $\mathbb{Z}_q$, where the definition above takes all of $\mathbb{Z}_q$ (Section 19.5.3).

## Related topics

- [Linear Sigma protocols are complete, special sound and special HVZK](../schnorr-and-chaum-pedersen-protocols/linear-sigma-protocols.md)

## Sources

- Dan Boneh and Victor Shoup, "A Graduate Course in Applied Cryptography", Version 0.6, 2023, Section 19.5.3 ((19.13), (19.14) and Figure 19.8) and Section 19.5.4, <https://toc.cryptobook.us/book.pdf>.
- Claus-Peter Schnorr, "Efficient Signature Generation by Smart Cards", Journal of Cryptology, 1991.
