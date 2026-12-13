# Hidden number problem

The hidden number problem defines the set of compatible secrets $\alpha\in\mathbb{F}_p^*$ for observations with multipliers $t_i\in\mathbb{F}_p^*$ and integer approximations $u_i$ of $\alpha t_i\bmod p$ with absolute error less than $p/2^{k+1}$.

Let $p$ be an odd prime, $k\in\mathbb{R}_{>1}$, and $n\in\mathbb{N}$, with indices $i\in\{1,\dots,n\}$. Here $\mathbb{F}_p^*$ is the set of nonzero elements of $\mathbb{F}_p$. For an integer $x$, write $\mathrm{MSB}_k(x)$ for any integer $u$ with $|x-u|<p/2^{k+1}$, where absolute error and the power $2^{k+1}$ are interpreted over the reals. Let $\mu$ be a joint probability mass function on $(\mathbb{F}_p^*)^n$ satisfying

$$
\mu(t)=\prod_{i=1}^{n}|\mathbb{F}_p^*|^{-1}
\qquad\text{for every }t\in(\mathbb{F}_p^*)^n,
$$

expressing independent uniform sampling of the multipliers.

The _hidden number problem_ (HNP) is the map $R$ from $(\mathbb{F}_p^*\times\mathbb{Z})^n$ to the subsets of $\mathbb{F}_p^*$ defined, for every tuple of observations $(t_i,u_i)_{i=1}^{n}$ and every $\alpha\in\mathbb{F}_p^*$, by

$$
\alpha\in R((t_i,u_i)_i)
\iff
\forall i\in\{1,\dots,n\},\quad
|\operatorname{rep}(\alpha t_i)-u_i|<\frac{p}{2^{k+1}}.
$$

Thus $R((t_i,u_i)_i)$ is the set of all $\alpha\in\mathbb{F}_p^*$ for which each $u_i$ is an $\mathrm{MSB}_k$ approximation of $\alpha t_i\bmod p$. Here $\alpha t_i\bmod p$ denotes the representative $\operatorname{rep}(\alpha t_i)$ in $\{0,\dots,p-1\}$, and the $u_i$ may be any integers.

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Section 21.7.1, Definition 21.7.2, Lemmas 21.7.3 and 21.7.5.
- D. Boneh and R. Venkatesan, "Hardness of computing the most significant bits of secret keys in Diffie-Hellman and related schemes", in *Advances in Cryptology — CRYPTO '96*, Lecture Notes in Computer Science, Springer, 1996, pp. 129–142, doi:10.1007/3-540-68697-5_11, for the non-adaptive version with independent uniform multipliers.
