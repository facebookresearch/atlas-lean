# Change of variables to coefficient coordinates in ER-SpUD

Let $n,p$ be positive integers, let $A\in\mathbb R^{n\times n}$ be invertible, and let $X\in\mathbb R^{n\times p}$. Set $Y=AX$. For a nonzero $r\in\mathbb R^n$, put $b=A^{-1}r$. The map $w\mapsto z=A^\top w$ is a bijection from $\{w\in\mathbb R^n:r^\top w=1\}$ to $\{z\in\mathbb R^n:b^\top z=1\}$. At corresponding points $w^\top Y=z^\top X$, so minimizing $\|w^\top Y\|_1$ on the first set is equivalent to minimizing $\|z^\top X\|_1$ on the second, where $\|u\|_1$ is the sum of the absolute values of the entries of $u$.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. A. Spielman, H. Wang, and J. Wright, “Exact Recovery of Sparsely-Used Dictionaries,” Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), PMLR 23, published proceedings version, Sections 5–5.1, equations (1)–(2), p. 37.5. https://proceedings.mlr.press/v23/spielman12.html
