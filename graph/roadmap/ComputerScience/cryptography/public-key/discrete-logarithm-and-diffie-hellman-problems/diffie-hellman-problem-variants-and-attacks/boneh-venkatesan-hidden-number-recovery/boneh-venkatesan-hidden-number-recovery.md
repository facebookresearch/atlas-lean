# Polynomial-time Boneh–Venkatesan hidden-number recovery

Let $p>2^{32}$ be prime, let $\alpha\in\mathbb{F}_p^*$, and set

$$
n=2\left\lceil\sqrt{\log_2p}\right\rceil,
\qquad
k=\left\lceil\sqrt{\log_2p}\right\rceil+\left\lceil\log_2\log_2p\right\rceil.
$$

Draw $t_1,\ldots,t_n$ independently and uniformly from $\mathbb{F}_p^*$ and let $u_i=\operatorname{MSB}_k([\alpha t_i]_p)$. Construct the hidden-number lattice $L$ with basis $B$ and target $u$. Run LLL with factor $\delta=1/4+1/\sqrt2$ on $B$, made integral by clearing the denominator of its last column as in Remark 17.5.5, to obtain an LLL-reduced basis of $L$. Run Babai's nearest-plane algorithm on $u$ with that basis, and if its output $v$ has last coordinate $v_{n+1}$, return $2^{k+1}v_{n+1}\bmod p$. This algorithm runs in time polynomial in $\log p$ and returns $\alpha$ with probability at least $1-2^{-n}$ over the multipliers.

## Depends on

- [Hidden number problem](../hidden-number-problem.md)
- [The hidden-number lattice and target](hidden-number-lattice.md)
- [The Lenstra–Lenstra–Lovász algorithm](../../../../../algebraic-and-numerical-algorithms/algebraic-and-number-theoretic-algorithms/lattice-basis-reduction/the-lenstralenstralovasz-algorithm.md)
- [Babai's nearest-plane algorithm](../../../../../algebraic-and-numerical-algorithms/algebraic-and-number-theoretic-algorithms/nearest-plane-and-lll-potential/babai-nearest-plane-algorithm.md)

## Proof depends on

- [The hidden secret gives a nearby lattice point](hidden-secret-gives-a-nearby-lattice-point.md)
- [Uniqueness near the hidden-number lattice target](hidden-number-lattice-uniqueness.md)
- [Babai's improved nearest-plane bound](../../../../../algebraic-and-numerical-algorithms/algebraic-and-number-theoretic-algorithms/nearest-plane-and-lll-potential/babai-nearest-plane-improved-lll-bound.md)

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; [author's extended and corrected version 2.0 Chapter 21](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch21.pdf) (read 12 December 2026), Corollary 21.7.10 and proof, printed p. 472, applying Remark 17.5.5 to clear the one non-integer column and using Theorem 21.7.9 for the stated success probability.
