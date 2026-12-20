# Coefficient growth from the radius of disc continuation

Let $U\subseteq\mathbb C$ be an open set containing $0$, let $F\colon U\to\mathbb C$ be holomorphic, and let $a_n=F^{(n)}(0)/n!$ $(n\ge 0)$ be its Taylor coefficients at $0$. For $s>0$, a holomorphic function $f$ on the disc $\{z:|z|<s\}$ represents $F$ near $0$ if $f=F$ on some neighbourhood of $0$. Let

$$d=\sup\{s>0:\ \text{some holomorphic function on }\{z:|z|<s\}\text{ represents }F\text{ near }0\}\in(0,\infty]$$

be the continuation radius; the set is nonempty because $U$ contains a disc about $0$, on which $F$ itself represents $F$. Then

$$\limsup_{n\to\infty}|a_n|^{1/n}=d^{-1},$$

with $d^{-1}=0$ when $d=\infty$.

## Proof depends on

- [Cauchy–Hadamard formula for a complex power series](../../../../../Analysis/sequences-and-series/power-series/cauchy-hadamard-complex-power-series.md)
- [The continuation radius of a holomorphic function at 0 is its Taylor radius](continuation-radius-taylor-radius.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem IV.7 (Exponential Growth Formula), disc clause, and its proof, p. 244, with exponential order, §IV.3.2, p. 243; analyticity as complex differentiability, Theorem IV.1, p. 232; entire functions, §IV.3.1, p. 243](https://ac.cs.princeton.edu/home/AC.pdf).
- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, [§3.2, equation (3.5), p. 79](https://acsvproject.com/PemantleWilsonMelczer23.pdf), for finite radius, under its assumption that $C_1^n<|a_n|<C_2^n$ for some $C_1,C_2>0$ and all sufficiently large $n$.
