# Homogeneous expansion of an inverse power on a cone

Write $q=A+R$ near the origin, with $A$ a nonzero homogeneous polynomial of degree $\alpha$ and $R$ holomorphic of order at least $\alpha+1$. Let $K$ be a closed cone on which $A$ has no zero away from $0$. Then $q$ is nonzero on the punctured cone sufficiently close to $0$. For real $s$, choose a local branch of $A^{-s}$ along each positive ray. Use the compatible branch $q^{-s}=A^{-s}(1+R/A)^{-s}$, taking the logarithm of $1+R/A$ to be zero at $1$. On those branches the expansion is absolutely convergent:

$$q(x)^{-s}=\sum_{n\ge0}\ \sum_{|m|\ge n(\alpha+1)} c_{m,n}\,x^m A(x)^{-s-n},\qquad c_{m,n}=[x^m]\binom{-s}{n}R(x)^n.$$

Here $m$ is a multi-index and $A^{-s-n}=A^{-s}A^{-n}$. Keeping only $|m|-\alpha n<N$, for any positive integer $N$, leaves an error $O(\|x\|^{-\alpha s+N})$ on the punctured cone as $x\to0$.

## Proof depends on

- [Normal convergence implies pointwise absolute convergence](../../../../../Analysis/sequences-and-series/convergence/normal-convergence-of-series-of-functions/summable-norm.md)

## Expansion

- Normalized analytic binomial expansion at $1$ and absolute multivariate Taylor majorization on a smaller neighbourhood (the two series used in Lemma 11.36).

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §11.3, Lemma 11.36, (11.12)–(11.13) and its binomial-series proof, printed p. 380; real-power convention, printed p. 381. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
