# Sine-penalty function for an integer polynomial

Let $n$ be a positive integer, and let $p,G\in\mathbb Z[t,x_1,\ldots,x_n]$ satisfy $G(a,x)>0$ for every $a\in\mathbb Z$ and $x\in\mathbb R^n$. For each $a\in\mathbb Z$, define the sine-penalty function $L_a:\mathbb R^n\to\mathbb R$ by

$$
L_a(x)=-2+4p(a,x)^2+G(a,x)\sum_{i=1}^n\sin^2(\pi x_i),\qquad x=(x_1,\ldots,x_n).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Bjorn Poonen, "Undecidable problems: a sampler", in Interpreting Gödel: Critical Essays, Cambridge University Press (2014), doi:10.1017/CBO9780511756306.015, arXiv:1204.0299v2, Section 9.1.3, defining formula in the proof sketch of Theorem 9.2, p. 14.
