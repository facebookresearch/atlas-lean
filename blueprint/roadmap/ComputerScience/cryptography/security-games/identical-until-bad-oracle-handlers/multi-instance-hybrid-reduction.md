# Multi-instance hybrid reduction for product distributions

Distinguishing $m \ge 1$ independent samples from two distributions $X$ and $Y$ reduces to single-sample distinguishing with exact advantage loss $1/m$ and additive sampling overhead for $m - 1$ auxiliary instances.

Let $m \ge 1$ be an integer, and let $X$ and $Y$ be efficiently samplable distributions over a domain $\mathcal{D}$ with sampling times $t_X$ and $t_Y$. Write $X^m$ and $Y^m$ for the $m$-fold product distributions of $m$ independent samples. Let $\mathcal{A} : \mathcal{D}^m \to \{0, 1\}$ be any probabilistic distinguisher running in time $T$.

**Theorem.** Construct the randomized single-sample distinguisher $\mathcal{B}(z)$ that samples a uniform index $i^* \leftarrow \{1, \dots, m\}$, draws independent $x_1, \dots, x_{i^*-1} \leftarrow X$ and $y_{i^*+1}, \dots, y_m \leftarrow Y$, and outputs $\mathcal{A}(x_1, \dots, x_{i^*-1}, z, y_{i^*+1}, \dots, y_m)$. Then $\mathcal{B}$ runs in expected time $T + (m - 1)\max(t_X, t_Y) + O(\log m)$ and satisfies

$$
\bigl|\Pr[\mathcal{B}(X) = 1] - \Pr[\mathcal{B}(Y) = 1]\bigr| = \frac{1}{m} \bigl|\Pr[\mathcal{A}(X^m) = 1] - \Pr[\mathcal{A}(Y^m) = 1]\bigr|.
$$

Consequently, computational indistinguishability of ensembles is closed under polynomially bounded independent repetition.

## Proof sketch

For $0 \le j \le m$, define hybrid $H_j$ to output $\mathcal{A}(x_1, \dots, x_j, y_{j+1}, \dots, y_m)$ with independent $x_r \leftarrow X$ and $y_r \leftarrow Y$. Then $H_0 = \mathcal{A}(Y^m)$ and $H_m = \mathcal{A}(X^m)$. Conditioned on $i^* = j + 1$ ($0 \le j < m$), $\mathcal{B}(X)$ induces $H_{j+1}$ and $\mathcal{B}(Y)$ induces $H_j$. Applying the uniform hybrid-averaging identity telescopes the average $\frac{1}{m} \sum_{j=0}^{m-1} (\Pr[H_{j+1} = 1] - \Pr[H_j = 1])$ to $\frac{1}{m}(\Pr[H_m = 1] - \Pr[H_0 = 1])$.

## Depends on

- [Distinguishing advantage](../games-and-advantages/advantage.md)
- [The hybrid step](../games-and-advantages/advantage-hybrid-uniform.md)

## Proof depends on

- [Distinguishing advantage](../games-and-advantages/advantage.md)
- [The hybrid step](../games-and-advantages/advantage-hybrid-uniform.md)

## Sources

- O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge University Press, 2001, Section 3.2.3, Theorem 3.2.6.
- M. Bellare and P. Rogaway, "The Security of Triple Encryption and a Framework for Code-Based Game-Playing Proofs", *EUROCRYPT 2006*, LNCS 4004 ([DOI 10.1007/11761679_25](https://doi.org/10.1007/11761679_25)).
- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, Section 3.11 ([toc.cryptobook.us](https://toc.cryptobook.us/book.pdf)).
