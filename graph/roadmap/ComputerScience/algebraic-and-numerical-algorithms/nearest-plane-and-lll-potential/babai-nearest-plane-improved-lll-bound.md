# Babai's improved nearest-plane bound

Let $d\ge1$, let $L\subseteq\mathbb{R}^d$ be a full-rank lattice, and let $b_1,\ldots,b_d$ be an LLL-reduced basis with respect to the Euclidean norm and factor

$$
\delta=\frac14+\frac1{\sqrt2}.
$$

For a target $w\in\mathbb{R}^d$, let $y\in L$ be the output of Babai's nearest-plane algorithm. Then every $x\in L$ satisfies

$$
\|y-w\|
\le \frac{2^{d/4}}{\sqrt{\sqrt2-1}}\,\|x-w\|
\le 1.6\,2^{d/4}\|x-w\|.
$$

Galbraith's Theorem 18.1.7 prints strict inequalities. They are non-strict here because when $w\in L$ and $x=w$, Babai's output is $w$ and both sides vanish; the proof estimate and the exercise hint give the displayed non-strict form.

## Depends on

- [Babai's nearest-plane algorithm](babai-nearest-plane-algorithm.md)
- [The Lenstra–Lenstra–Lovász algorithm](../lattice-basis-reduction/the-lenstralenstralovasz-algorithm.md)

## Proof depends on

- [LLL-reduced bases approximate the shortest lattice vector](lll-reduced-short-vector.md)

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; [author's extended and corrected version 2.0 Chapter 18](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch18.pdf) (read 12 December 2026), Theorem 18.1.7 and Exercise 18.1.8, printed p. 386.
