# Roots of derivatives of a polynomial whose roots have large valuation

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $\bar K$ an algebraic closure and $v$ a valuation of $\bar K$ extending that of $K$. Let $R \in \bar K[X]$ be a monic polynomial of degree $d \ge 2$ such that $v(\lambda) \ge r$ for every root $\lambda$ of $R$ in $\bar K$, and for an integer $m$ with $0 < m < d$ let $R^{(m)}$ be the $m$-th derivative of $R$. Then $R^{(m)}$ has a root $\mu \in \bar K$ with

$$v(\mu) \ge r - \frac{1}{d-m}\,v\!\left(\binom{d}{m}\right).$$

The proof writes $R = \prod_{i=1}^d (X - \lambda_i) = \sum_{i=0}^d b_iX^i$, where $b_i$ is homogeneous of degree $d - i$ in the $\lambda_j$ (Vieta's formulas; Mathlib: `Multiset.prod_X_sub_C_coeff`), so $v(b_i) \ge (d-i)r$; and

$$\frac{1}{m!}R^{(m)} = \sum_{i=m}^{d} \binom{i}{m} b_iX^{i-m} = \binom{d}{m}(X - \mu_1)\cdots(X - \mu_{d-m})$$

(the $m$-th Hasse derivative, Mathlib: `Polynomial.hasseDeriv`), so $b_m = \binom{d}{m}(-1)^{d-m}\mu_1\cdots\mu_{d-m}$ and $\sum_i v(\mu_i) = v(b_m) - v\binom{d}{m} \ge (d-m)r - v\binom{d}{m}$.

## Depends on

None among the pages.

## Proof depends on

None among the pages.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §4.1, p. 87 (setting); §4.1.2, Lemma 4.5 with its proof, p. 89 (stated for a monic $R \in \bar E[X]$, $E$ an algebraic extension of $K$).
