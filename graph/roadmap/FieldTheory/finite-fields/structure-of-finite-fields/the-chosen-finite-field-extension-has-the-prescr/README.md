# The chosen finite-field extension has the prescribed positive degree

Let $k$ be a finite field of prime characteristic $p$, and let $n$ be a positive natural number. Put $d=[k:\mathbb F_p]$. The chosen extension uses the splitting field of $X^{p^{dn}}-X$ over $\mathbb F_p$, equipped with a chosen $\mathbb F_p$-embedding of $k$. Its vector-space dimension over $k$ with that algebra structure is $n$. The chosen extension model lies in the lowest type universe; the base field need not.

## Idea

There are two dimension counts: the model is constructed over $\mathbb F_p$, but the theorem measures dimension over $k$. The factor $[k:\mathbb F_p]$ in the construction keeps these counts distinct.

## Statements

- [The dimension of the chosen extension model](the-dimension-of-the-chosen-extension-model.md) — `FiniteField.finrank_extension`.
