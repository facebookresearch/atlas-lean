# Inclusion–exclusion for a character sum on the avoidance set

Let $q$ be a prime power, let $n\ge 2$ be an integer, and let $A_1,\ldots,A_n$ be distinct $\mathbb F_q$-affine hyperplanes in $E=\mathbb F_{q^n}$. Assume that for every nonempty $J\subseteq\{1,\ldots,n\}$, the intersection $A_J=\bigcap_{j\in J}A_j$ is a translate of an $\mathbb F_q$-linear subspace of dimension $n-|J|$. Write $S=\bigcap_{i=1}^n(E\setminus A_i)$. Let $\chi:E^\times\to\mathbb C^\times$ be a group homomorphism that is not identically $1$ on $E^\times$, and extend it to $E$ by $\chi(0)=0$. Then

$$
\sum_{x\in S}\chi(x)=\sum_{\varnothing\ne J\subseteq\{1,\ldots,n\}}(-1)^{|J|}\sum_{x\in A_J}\chi(x).
$$

## Depends on

- [The avoidance set of affine hyperplanes](hyperplane-avoidance-set.md)
- [The Galois field with pⁿ elements](../../../finite-field-existence.md)
- [Submodule](../../../../../Algebra/modules/submodule.md)
- [Hyperplane arrangement](../../../../../Combinatorics/partially-ordered-sets/m-bius-algebras-and-flag-vectors/is-hyperplane-arrangement.md)

## Proof depends on

None.

## Sources

- Arthur Fernandes and Lucas Reis, "On primitive elements of finite fields avoiding affine hyperplanes", Finite Fields and Their Applications 76 (2021), article 101911, doi:10.1016/j.ffa.2021.101911; arXiv:2104.10251v1, §2.1, p. 3, and proof of Theorem 3.1, pp. 4–5.
