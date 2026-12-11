# Big-O bound for a Laplace integral at a finite-order zero

Let $\varepsilon>0$, let $k\ge1$ be an integer and let $\ell>0$ be real. Let $A:[0,\varepsilon]\to\mathbb R$ be Lebesgue integrable with $A(x)=O(x^\ell)$ as $x\to0^+$. Let $\phi:[0,\varepsilon]\to\mathbb R$ be continuous, with $\phi(x)>0$ for every $0<x\le\varepsilon$ and $\phi(x)/x^k\to1$ as $x\to0^+$. Then, as the real parameter $\lambda\to+\infty$,

$$\int_0^\varepsilon A(x)\,e^{-\lambda\phi(x)}\,dx=O\!\left(\lambda^{-(1+\ell)/k}\right).$$

## Expansion

Proof prerequisites:

- [Change of variables in the Lebesgue integral on the line](../../../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, Ch. 4, §4.1, the exact monomial integral (4.3) and Remark 4.2, printed p. 108; Lemma 4.3 and its proof, printed p. 109. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
