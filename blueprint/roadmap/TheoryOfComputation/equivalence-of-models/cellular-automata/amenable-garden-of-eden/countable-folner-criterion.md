# The countable Følner criterion

A countable group $G$ satisfies the [left Følner condition](../../../../GroupTheory/geometric-group-theory/amenable-groups/is-amenable.md) if and only if it admits a [right Følner sequence](right-folner-sequences.md).

## Proof sketch

Choose an increasing sequence of finite sets $K_n$ whose union is $G$. Apply the left Følner condition with $K_n^{-1}$ and tolerance $1/(n+1)$ to obtain $E_n$, and put $F_n=E_n^{-1}$. Inversion sends $F_ng\triangle F_n$ bijectively to $g^{-1}E_n\triangle E_n$, so the required ratios tend to zero. A finite group may use the constant sequence $G$.

Conversely, given a finite $K\subseteq G$ and $\varepsilon>0$, choose one sufficiently late $F_n$ for all the finitely many elements of $K^{-1}$. Then $E=F_n^{-1}$ satisfies the left Følner condition for $K$.

## Depends on

- [Amenable groups](../../../../GroupTheory/geometric-group-theory/amenable-groups/is-amenable.md)
- [Right Følner sequences](right-folner-sequences.md)

## Proof depends on

None beyond these definitions and the diagonal choice over an enumeration of a countable set.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.1, Definition 5.1 and equations (5.1)–(5.3). The proof above explicitly translates that right-sequence convention to the left finite-set convention used by the linked amenability page.
