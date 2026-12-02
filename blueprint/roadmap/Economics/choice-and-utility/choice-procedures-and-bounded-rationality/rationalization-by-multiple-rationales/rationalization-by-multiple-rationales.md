# Rationalization by multiple rationales

Let $X$ be a nonempty finite set with $N \ge 1$ elements and let $\mathcal P_X$ be the set of nonempty subsets of $X$. A *choice function* on $X$ assigns to each $A \in \mathcal P_X$ a single element $c(A) \in A$. A finite family $(\succ_k)_{k=1}^{K}$ of strict linear orders on $X$ is a *rationalization by multiple rationales* (RMR) of $c$ when for every $A \in \mathcal P_X$ there is some $k$ such that $c(A)$ is the $\succ_k$-greatest element of $A$. The *rationalization number* $r(c)$ is the least $K$ for which $c$ has an RMR with $K$ orders.

Every choice function has an RMR with $N$ orders: for each $x \in X$ take an order that ranks $x$ first. So $r(c)$ is well defined and $1 \le r(c) \le N$; $r(c) = 1$ exactly when $c$ picks the greatest element of every menu for one fixed strict linear order.

The same definition applies when $c$ is defined only on a family $\mathcal D \subseteq \mathcal P_X$ of menus: the RMR condition is then required for every $A \in \mathcal D$.

## Depends on

None.

## Proof depends on

None: a definition has no proof.

## Sources

- G. Kalai, A. Rubinstein and R. Spiegler, "Rationalizing choice functions by multiple rationales", *Econometrica* 70(6) (2002), 2481–2488, <https://doi.org/10.1111/j.1468-0262.2002.00446.x>, Section 1 (definition of RMR and of $r(c)$) and the opening of Section 2 (the bound $N$). The source takes $X$ nonempty tacitly (its orders have top elements, Lemma 0), and it calls the orders "strict preference relations" with chosen elements "maximal"; the page reads them as strict linear orders with greatest elements, as the source does throughout. The domain variant is the one the source uses for its median procedure in Section 3.2.
