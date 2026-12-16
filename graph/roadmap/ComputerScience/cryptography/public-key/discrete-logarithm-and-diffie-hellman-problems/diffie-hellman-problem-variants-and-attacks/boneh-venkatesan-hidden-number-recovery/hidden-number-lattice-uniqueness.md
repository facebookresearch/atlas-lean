# Uniqueness near the hidden-number lattice target

Let $p>2^8$ be prime, let $\alpha\in\mathbb{F}_p^*$, and set

$$
n=2\left\lceil\sqrt{\log_2p}\right\rceil,
\qquad
\mu=\frac12\sqrt{\log_2p}+3.
$$

Let $k\in\mathbb{R}$ satisfy $\log_2p-1\ge k>\mu$. Draw $t_1,\ldots,t_n$ independently and uniformly from $\mathbb{F}_p^*$, choose $u_i$ with $|u_i-[\alpha t_i]_p|<p/2^{k+1}$, and construct the hidden-number lattice $L$ and target $u$. With probability at least $1-2^{-n}$ over the multipliers, every $v\in L$ satisfying

$$
\|v-u\|<\frac{p}{2^{\mu+1}}
$$

has the form

$$
v=\left([\beta t_1]_p,\ldots,[\beta t_n]_p,\frac{\beta}{2^{k+1}}\right)
$$

for an integer $\beta\equiv\alpha\pmod p$.

## Depends on

- [The hidden-number lattice and target](hidden-number-lattice.md)

## Proof depends on

None.

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; [author's extended and corrected version 2.0 Chapter 21](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch21.pdf) (read 12 December 2026), Theorem 21.7.9 and proof, printed p. 471.
