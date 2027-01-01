# Gel'fand–Dikii $\tau$-functions in descendant variables

Fix an integer $r\ge 2$ and formal genus parameter $\hbar$. Use the hierarchy times $T_1,T_2,\ldots$ of Buryak–Clader–Tessler, with $x=T_1$. For $k=rd+a+1$ with $d\ge 0$ and $0\le a\le r-2$, the convention relating these times to the descendant variables is

$$
T_k=\frac{t_d^a}{(-r)^{\frac{3k}{2(r+1)}-\frac12-d}\,k!_r},
\qquad k!_r=\prod_{j=0}^d(a+1+rj).
$$

Use a consistent choice of the $2(r+1)$-st root of $-r$. The times $T_{mr}$, $m\ge 1$, have no descendant variables.

Work over $\mathbb C[\hbar,\hbar^{-1}][[T_1,T_2,\ldots]]$. A formal pseudodifferential operator is a series in $\partial=\partial_x$ with powers bounded above, coefficients on the left and product given by

$$
\partial^j\circ f=\sum_{\ell\ge 0}\binom{j}{\ell}(\partial_x^\ell f)\partial^{j-\ell}\qquad(j\in\mathbb Z).
$$

Write $A_+$ and $A_-$ for the parts in nonnegative and negative powers, respectively. A normalized $r$-th Gel'fand–Dikii $\tau$-function is a series $Z$ with $Z(0)=1$, independent of all $T_{mr}$, for which there are operators

$$
L=\partial+\sum_{j\ge 1}u_j\partial^{-j},\qquad
P=1+\sum_{j\ge 1}p_j\partial^{-j},\qquad L=P\partial P^{-1},\qquad (L^r)_-=0
$$

satisfying, for each $k\ge 1$,

$$
\partial_{T_k}L=\hbar^{k-1}[(L^k)_+,L],\qquad
\partial_{T_k}P=-\hbar^{k-1}(L^k)_-P.
$$

The bracket is the commutator. The symbol of the dressing operator $P$ must satisfy, in a formal variable $z$,

$$
1+\sum_{j\ge 1}p_jz^{-j}=
\frac{Z\bigl((T_k-1/(k\hbar^{k-1}z^k))_{k\ge 1}\bigr)}{Z(T)}.
$$

## Depends on

- [The $r$-spin descendant variables and genus parameter](descendants.md)

## Proof depends on

- [The $r$-spin descendant variables and genus parameter](descendants.md)

## Expansion

Separate the formal pseudodifferential operator algebra, dressing and symbol identities for the Kadomtsev–Petviashvili hierarchy, and the reduction $(L^r)_-=0$.

## Sources

- [A. Buryak, E. Clader and R. J. Tessler, *Closed extended $r$-spin theory and the Gelfand–Dickey wave function* (arXiv:1710.04829v3, §§4.1–4.2, pp. 12–14, (4.1)–(4.3), the shift operator and $\tau$-function on p. 13, (4.5)–(4.7); $\varepsilon=\hbar$)][buryak2019closed].

[buryak2019closed]: https://arxiv.org/abs/1710.04829v3
