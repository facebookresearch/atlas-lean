# The chosen finite-field extension has the prescribed positive degree

Let $k$ be a finite field of prime characteristic $p$, and let $n$ be a positive natural number. Write $\mathbb F_p$ for the prime subfield of $k$, let $d=[k:\mathbb F_p]$ be the dimension of $k$ over that subfield, and let $X$ be an indeterminate. The chosen extension uses the splitting field of $X^{p^{dn}}-X$ over $\mathbb F_p$, equipped with a chosen $\mathbb F_p$-embedding of $k$. Its vector-space dimension over $k$ with that algebra structure is $n$. The chosen extension model lies in the lowest type universe; the base field need not.

## Idea

Since $|k|=p^d$, the model has $p^{dn}=(p^d)^n=|k|^n$ elements. A vector space of dimension $m$ over $k$ has $|k|^m$ elements, so comparing exponents gives $m=n$.

## Statements

- [The dimension of the chosen extension model](the-dimension-of-the-chosen-extension-model.md) — `FiniteField.finrank_extension`.
