# Lower bound on the order at zero of a polynomial Wronskian

**Lemma (Chattopadhyay et al., Lemma 2.4).** Let $K$ be a field of characteristic zero and let $f_1,\ldots,f_\ell\in K[X]$, where $\ell\ge 1$. Let $W$ be their Wronskian, the determinant with entry $f_j^{(i)}$ in row $i$ and column $j$ for $0\le i<\ell$ and $1\le j\le\ell$, where $f_j^{(i)}$ is the $i$th formal derivative. If $W\ne 0$, then

$$\operatorname{ord}_0(W)\ge \sum_{j=1}^{\ell}\operatorname{ord}_0(f_j)-\binom{\ell}{2}.$$

Here $\operatorname{ord}_0(g)$ is the greatest integer $r\ge 0$ for which $X^r$ divides the nonzero polynomial $g$. The condition $W\ne 0$ ensures that no $f_j$ is zero.

**Proof.** Whenever $f_j^{(i)}$ is nonzero, differentiation can lower the order at zero by at most $i$. Each nonzero product in the determinant expansion uses each column once and uses the derivative orders $0,1,\ldots,\ell-1$ once each. Its order is therefore at least the sum of the orders of the $f_j$ minus $0+1+\cdots+(\ell-1)=\binom{\ell}{2}$. Summing the signed products cannot introduce a term of lower degree.

## Depends on

- [Wronskian of a finite family of polynomials](../polynomial-wronskian.md)

## Proof depends on

- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Sources

- Arkadev Chattopadhyay, Bruno Grenet, Pascal Koiran, Natacha Portier and Yann Strozecki, [*Computing the multilinear factors of lacunary polynomials without heights*](https://doi.org/10.1016/j.jsc.2020.04.013), *Journal of Symbolic Computation* 104 (2021), 183–206. [arXiv:1311.5694v2](https://arxiv.org/abs/1311.5694v2), §2.1, Definition 2.2 and Lemma 2.4, pp. 5–6.
