# From vector-secret to matrix-secret decision LWE

Fix a positive modulus $q$, secret dimension $d$, sample count $N$, number of secret columns $r\ge1$, and Gaussian width $s>0$. Use the uniform public matrix $A\in\mathbb Z_q^{N\times d}$ and independent uniform secret columns. A distinguisher of advantage $\delta$ for $[A,AS+E]$ against uniform, with $S\in\mathbb Z_q^{d\times r}$ and independent width-$s$ integer Gaussian errors reduced modulo $q$, yields a distinguisher of advantage $\delta/r$ for the one-column problem at the **same** $q,d,N,s$. This is a polynomial-time oracle reduction in the sampling model of decision LWE.

## Proof sketch

Hybrid $i$ uses $i$ genuine columns and $r-i$ uniform columns after $A$. Place the input column at a uniformly chosen transition, generate the genuine columns with fresh secrets and noise using the input matrix $A$, and fill the rest uniformly. The differences of consecutive acceptance probabilities telescope.

## Depends on

- [Decision LWE with a shared public matrix and a matrix secret](matrix-secret-lwe.md)
- [Distinguishing advantage](../../../../security-games/games-and-advantages/advantage.md)

## Proof depends on

- [The hybrid step](../../../../security-games/games-and-advantages/advantage-hybrid-uniform.md)

## Sources

- D. Micciancio, [“On the Hardness of Learning With Errors with Binary Secrets,”](https://doi.org/10.4086/toc.2018.v014a013) *Theory of Computing* 14(13), 2018, §2.4, Lemma 2.9 and its proof.
- A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures,” [FOCS 2022](https://doi.org/10.1109/FOCS54457.2022.00112); numbering from the [full version, arXiv:2204.02550v3](https://arxiv.org/abs/2204.02550v3), §4, proof of Corollary 4.
