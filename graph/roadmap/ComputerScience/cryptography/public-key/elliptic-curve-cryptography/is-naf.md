# Non-adjacent form

A non-adjacent form (NAF) of an integer $a$ is a signed binary expansion $a=\sum_i a_i2^i$ with digits in $\{-1,0,1\}$ and no two adjacent nonzero digits.

Let $a\in\mathbb{Z}$. A representation

$$
a=\sum_{i=0}^{l}a_i2^i,\qquad a_i\in\{-1,0,1\},
$$

by a finite sequence of digits $a_0,\dots,a_l$, least significant first, is a *non-adjacent form* of $a$ if $a_ia_{i+1}=0$ for all $0\le i<l$; if $a_l\ne0$, its length is $l+1$.

Here $a$ is any integer, zero and negative integers included, and the sequence may be empty ($l=-1$): the empty sequence, whose sum is $0$, is a NAF of $0$. The last digit $a_l$ may be $0$.

## Remarks

The source's claims beyond the statement above. Negating every digit of a NAF of $a$ gives [a NAF of $-a$](neg.md) (Exercise 11.1.7, p. 239). The [right-to-left algorithm](is-naf-naf.md) (Algorithm 6, p. 239) outputs a NAF of every positive integer (Exercise 11.1.2, p. 238). For a positive integer $a$, [the signed binary expansion $((3a)-(a))/2$](is-naf-three-mul-sub-digits.md), obtained by subtracting the binary digits of $a$ from those of $3a$ position by position, without carries, and discarding the least significant digit, is a NAF of $a$ (Lemma 11.1.4 and the paragraph before it, p. 238).

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; read as the author's extended and corrected version 2.0 of Chapter 11, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, in its numbering and page numbers: Definition 11.1.1 (p. 238), stated there for $a\in\mathbb{N}$, the positive integers in the book's notation; Exercise 11.1.2 and Lemma 11.1.4 (p. 238); Algorithm 6 and Exercise 11.1.7 (p. 239).
