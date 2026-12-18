# Uniqueness of the non-adjacent form

Every positive integer has exactly one non-adjacent form whose last digit is nonzero.

A [non-adjacent form](../is-naf.md) (NAF) of an integer $a$ is a finite sequence of digits $a_0,\dots,a_l\in\{-1,0,1\}$, least significant first, with $a=\sum_{i=0}^{l}a_i2^i$ and $a_ia_{i+1}=0$ for $0\le i<l$.

**Theorem.** Let $a\ge1$ be an integer. If $(a_0,\dots,a_l)$ and $(a'_0,\dots,a'_{l'})$ are NAFs of $a$ with $a_l\ne0$ and $a'_{l'}\ne0$, then $l=l'$ and $a_i=a'_i$ for all $i$. Moreover, $a$ has exactly one NAF whose last digit is nonzero.

## Remarks

The source's claims beyond the statement above. Lemma 11.1.8 (p. 239) states that the NAF representation of every integer $a\in\mathbb{Z}$ is unique, not only of a positive one; its proof treats positive integers, after a reduction it states without loss of generality. Section 11.1.1 (p. 238) attributes the uniqueness of the NAF to Reitwiesner. The existence of a NAF is the subject of Exercise 11.1.2 (p. 238), on the right-to-left algorithm.

Other pages state these related results. [The right-to-left algorithm](../is-naf-naf.md) outputs a NAF of every integer, with a nonzero last digit when the output is nonempty.

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843 (not read; unverified); read in the author's extended and corrected version 2.0 of Chapter 11, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, in its numbering and page numbers: Lemma 11.1.8 (p. 239), with non-adjacent forms as in Definition 11.1.1 (p. 238), stated there for $a\in\mathbb{N}$; Section 11.1.1 and Exercise 11.1.2 (p. 238).
