# Matching nonzero roots when cyclic resultants agree

Suppose $f,g\in\mathbb C[X]$ are nonzero, neither has a root of unity as a zero, and $r_m(f)=r_m(g)$ for every integer $m\ge1$. Write $\ell_1,\ell_2$ for the multiplicities of zero in $f,g$, respectively, and $a,b$ for their leading coefficients. The nonzero root lists of $f$ and $g$, counted with multiplicity, have the same length $d$. They can be ordered as $\alpha_1,\ldots,\alpha_d$ and $\beta_1,\ldots,\beta_d$ so that, for some integer $0\le s\le d$,

$$\alpha_i=\beta_i\quad(1\le i\le s),\qquad \alpha_i=\beta_i^{-1}\quad(s<i\le d).$$

In this matching the number $d-s$ of selected indices is congruent to $\ell_2-\ell_1$ modulo $2$, and

$$\frac{a}{b}=\prod_{i=s+1}^d\beta_i.$$

Here $d$ counts only the nonzero roots, not the total degree of either polynomial.

## Depends on

- [The cyclic resultant sequence of a polynomial](cyclic-sequence.md)
- [Reading cyclic resultants from the roots](root-product.md)
- [How a zero root changes every cyclic resultant](zero-roots.md)

## Proof depends on

- [Reading cyclic resultants from the roots](root-product.md)
- [How a zero root changes every cyclic resultant](zero-roots.md)

## Expansion

The missing inputs for the matching in Hillar’s proof on pp. 12–13 are the divisor identity (4.1) and the binomial-factor comparison in Lemma 2.8.

## Sources

- Christopher J. Hillar, [*Cyclic Resultants*](https://arxiv.org/pdf/math/0401220v3), J. Symbolic Comput. 39 (2005), 653–669; arXiv:math/0401220v3, §4, proof of Theorem 1.1, pp. 12–13, specifically the numbered conclusions (1)–(3) on p. 13.
