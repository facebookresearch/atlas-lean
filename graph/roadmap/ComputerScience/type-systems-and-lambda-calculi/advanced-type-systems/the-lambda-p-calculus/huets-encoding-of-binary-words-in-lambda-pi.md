# Huet's encoding of binary words in λΠ

In the full λΠ-calculus with β-conversion, fix the following context, writing $U$ for $T\to T$:

$$
\Gamma_0 = [T:\mathsf{Type},\ a:U,\ b:U,\ c:T,\ d:T,\ P:T\to\mathsf{Type},\ F:\Pi x{:}T.\,P\,x\to T].
$$

Encode a word $w$ over $\{A,B\}$ by a term $\widehat w$ of type $U$ in $\Gamma_0$. The empty word acts as the identity. Each initial letter applies its corresponding function to the result for the rest of the word:

$$
\widehat\varepsilon=\lambda y{:}T.\,y,\qquad
\widehat{Aw}=\lambda y{:}T.\,a\,(\widehat w\,y),\qquad
\widehat{Bw}=\lambda y{:}T.\,b\,(\widehat w\,y).
$$

Write $\widetilde w=|\widehat w|$ for the [erasure](objects-and-erasure-in-lambda-pi.md) of this term, without first reducing it.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [Erasure of λΠ objects and typability of pure terms](objects-and-erasure-in-lambda-pi.md)

## Proof depends on

None.

## Sources

- G. Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, LNCS 664, 139–145, [arXiv:2306.07599v1](https://arxiv.org/abs/2306.07599v1), §4, p. 4, opening context and Definition 5 (attributed there to Huet).
