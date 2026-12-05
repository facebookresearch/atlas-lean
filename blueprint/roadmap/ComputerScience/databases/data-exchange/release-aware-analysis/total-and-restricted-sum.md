# A total need not determine a restricted sum

Even knowing which unit is now excluded does not in general tell us its contribution to an earlier total.

Fix two distinct units $u,v$. A database $D$ consists of one nonnegative integer weight $x$ for $u$ and one weight $y$ for $v$. Let $T(D)=x+y$ and $Q(D)=y$, the sum after excluding $u$. There is no function $f:\mathbb N\to\mathbb N$ such that for **every** such database $f(T(D))=Q(D)$. Even adjoining the number of observations to the view does not suffice on this class.

## Proof idea

Compare the databases with weights $(10,8)$ and $(8,10)$ in the order $(u,v)$. Both have count two and sum eighteen. Keeping only $v$ gives eight and ten, respectively. A function on the same input cannot return both. These are two possible histories, not two time steps in one history.

## What additional information buys

Per-unit subtotals, or retained rows with unit keys, distinguish these histories. Knowing the removed weight also permits subtraction from this additive total. Neither operation changes copies of a previously published number.

## Depends on

- [Determinacy of a query by views](../../views-and-query-rewriting/determinacy-of-a-query-by-views.md)

## Proof depends on

- [Determinacy of a query by views](../../views-and-query-rewriting/determinacy-of-a-query-by-views.md)

## Sources

- [Nash, Segoufin and Vianu, *Views and Queries: Determinacy and Rewriting* (2010), §2, definition of determinacy](https://www.di.ens.fr/~segoufin/Papers/Mypapers/views.pdf). The two-row example instantiates the equal-view, unequal-query test; the paper is not a policy on withdrawing data.
