# Boneh–Venkatesan hidden-number recovery

Let $p>2^{32}$ be prime, let $\alpha\in\mathbb{F}_p^*$, and set

$$
n=2\left\lceil\sqrt{\log_2p}\right\rceil,
\qquad
k=\left\lceil\sqrt{\log_2p}\right\rceil+\left\lceil\log_2\log_2p\right\rceil.
$$

Given $n$ hidden-number samples with independent uniform multipliers, LLL reduction with factor $\delta=1/4+1/\sqrt2$ followed by Babai's nearest-plane algorithm recovers $\alpha$ in time polynomial in $\log p$, with probability at least $1-2^{-n}$ over the multipliers.

## Idea

The samples define a lattice and a target. The hidden value itself determines a lattice point near that target, while a counting argument shows that, with high probability, no wrong residue can determine any lattice point in a slightly larger neighbourhood. The stronger nearest-plane estimate at the chosen LLL factor puts Babai's output inside that unique neighbourhood.

## Statements

- [Polynomial-time Boneh–Venkatesan hidden-number recovery](boneh-venkatesan-hidden-number-recovery.md)
- [The hidden-number lattice and target](hidden-number-lattice.md)
- [The hidden secret gives a nearby lattice point](hidden-secret-gives-a-nearby-lattice-point.md)
- [Uniqueness near the hidden-number lattice target](hidden-number-lattice-uniqueness.md)

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; [author's extended and corrected version 2.0 Chapter 21](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch21.pdf) (read 12 December 2026), Definition 21.7.7, Lemma 21.7.8, Theorem 21.7.9 and Corollary 21.7.10, printed pp. 470–472.
