# Order at zero of an independent sum of shifted powers

**Lemma (Chattopadhyay et al., proof of Theorem 2.1, equation (1)).** Let $K$ be a field of characteristic zero, let $u,v\in K$ satisfy $uv\ne 0$, and let $\ell\ge 1$ be an integer. For $1\le j\le\ell$, let $\alpha_j,\beta_j$ be integers at least $\ell$, with $\alpha_1\le\cdots\le\alpha_\ell$. Suppose that the polynomials $f_j=X^{\alpha_j}(uX+v)^{\beta_j}\in K[X]$ are linearly independent over $K$. For coefficients $a_1,\ldots,a_\ell\in K$ with $a_1\ne 0$, set $P=\sum_{j=1}^{\ell}a_jf_j$. Then $P$ is nonzero and

$$\operatorname{ord}_0(P)\le \alpha_1+\binom{\ell}{2}.$$

Here $\operatorname{ord}_0(g)$ is the greatest integer $r\ge 0$ for which $X^r$ divides the nonzero polynomial $g$.

**Proof.** Linear independence and $a_1\ne 0$ imply $P\ne 0$. Over a field of characteristic zero, a linearly independent family of polynomials has a nonzero Wronskian, so the Wronskian $W$ of the $f_j$ is nonzero. Replace its first column by the column of $P$ and its derivatives. By linearity, this is the combination of the original columns with coefficients $a_j$; all terms except the one with coefficient $a_1$ have a repeated column. The resulting determinant is $a_1W\ne 0$, since $a_1\ne 0$ and $W\ne 0$. Multiplication by the nonzero constant $a_1$ gives $\operatorname{ord}_0(a_1W)=\operatorname{ord}_0(W)$. Since $v\ne 0$, the order of $f_j$ is $\alpha_j$. Apply the [Wronskian lower bound](wronskian-order-lower-bound.md) to the nonzero determinant $a_1W$ and the [shifted-power Wronskian upper bound](upper-bound-for-the-shifted-power-wronskian.md) to $W$ to obtain

$$\operatorname{ord}_0(P)+\sum_{j=2}^{\ell}\alpha_j-\binom{\ell}{2}\le \operatorname{ord}_0(W)\le \sum_{j=1}^{\ell}\alpha_j.$$

Subtracting the common sum over $j\ge 2$ gives the claimed bound.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Field theory reading route](../../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), under Prerequisites, for characteristic zero.

## Proof depends on

- [Wronskian of a finite family of polynomials](../polynomial-wronskian.md), for the determinant and its column replacement.
- Characteristic-zero Wronskian criterion: the Wronskian of a finite family of polynomials over a field of characteristic zero is nonzero exactly when the family is linearly independent over that field (Chattopadhyay et al., arXiv v2, §2.1, Proposition 2.3, p. 5).
- [Lower bound on the order at zero of a polynomial Wronskian](wronskian-order-lower-bound.md)
- [Order at zero of a Wronskian of shifted powers](upper-bound-for-the-shifted-power-wronskian.md)

## Sources

- Arkadev Chattopadhyay, Bruno Grenet, Pascal Koiran, Natacha Portier and Yann Strozecki, [*Computing the multilinear factors of lacunary polynomials without heights*](https://doi.org/10.1016/j.jsc.2020.04.013), *Journal of Symbolic Computation* 104 (2021), 183–206. [arXiv:1311.5694v2](https://arxiv.org/abs/1311.5694v2), §2.1, Proposition 2.3 and Lemmas 2.4–2.5, pp. 5–6; first paragraph of the proof of Theorem 2.1 and equation (1), p. 7.
