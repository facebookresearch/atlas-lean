# Integer model-based projection by Cooper substitution

Let $T$ be the first-order theory of $\mathbb Z$ in linear arithmetic with integer constants and divisibility by nonzero integer constants. Let $\phi(x,\mathbf y)$ be quantifier-free in negation normal form, with free variables among the distinct variables $x$ and a finite, possibly empty tuple $\mathbf y$. Every literal containing $x$ must be a positive atom of one of the forms

$$
x=e,\qquad \ell<x,\qquad x<u,\qquad d\mid(\pm x+w),
$$

where $e,\ell,u,w$ are integer affine terms in $\mathbf y$ and $d$ is a nonzero integer. Let $D$ be the least common multiple of the absolute values of the divisors in $\phi$, with $D=1$ if there are none. Fix a strict total order on the equality terms and lower bounds occurring in these atoms.

For a model $M$ of $T$ and a valuation $\nu$ satisfying $\phi$, write $r(t)$ for the unique numeral in $\{0,\ldots,D-1\}$ such that $D\mid(t-r(t))$ holds at $(M,\nu)$. Write $\phi[s]$ for substitution of $s$ for $x$. Select the output $P(M,\nu)$ as follows, evaluating all tests at $(M,\nu)$ and breaking ties by the fixed order:

1. If a true atom $x=e$ occurs, output $\phi[e]$ for the first such $e$.
2. Otherwise, if a true atom $\ell<x$ occurs, choose such an $\ell$ of greatest value. Output $\phi[\ell+1+r(x-\ell-1)]$.
3. Otherwise replace every $x=e$ and $\ell<x$ by false, every $x<u$ by true, and $x$ in the divisibility atoms by $r(x)$. Leave all other literals and all Boolean connectives unchanged.

Then $P$ is a [model-based projection](model-based-projection.md) for $\exists x\,\phi(x,\mathbf y)$. Its outputs are quantifier-free in $\mathbf y$, each holds at the selecting model and valuation, and their finite disjunction is equivalent to $\exists x\,\phi$ modulo $T$. An empty image has disjunction false.

## Depends on

- [Model-based projection](model-based-projection.md)

## Proof depends on

- [Cooper's theorem](../../../../TheoryOfComputation/decision-procedures/presburger-arithmetic-and-real-addition/cooper-s-theorem.md)

## Sources

- A. Komuravelli, A. Gurfinkel, and S. Chaki, "SMT-based Model Checking for Recursive Programs", CAV (2014), arXiv:1405.4028v2, Section 5, pp. 11–12, and Appendix G, pp. 27–28, equations (9)–(11) and Lemma 7.
