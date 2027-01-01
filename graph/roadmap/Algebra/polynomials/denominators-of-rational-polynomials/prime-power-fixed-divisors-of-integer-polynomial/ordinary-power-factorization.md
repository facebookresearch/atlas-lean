# Product and intersection of ordinary residue-class ideal powers

Let $p$ be a positive prime and $n\geq 1$ an integer. In $R=\mathbb Z[X]$, let $I_p$ be the ideal of polynomials $f\in R$ such that $p$ divides $f(a)$ for every $a\in\mathbb Z$, and put $M_j=(p,X-j)$ for each integer $j$ with $0\leq j<p$. The ideals $M_j^n$ are pairwise comaximal, meaning that the sum of any two distinct members is $R$. Their product and intersection satisfy

$$
I_p^n=\prod_{j=0}^{p-1}M_j^n=\bigcap_{j=0}^{p-1}M_j^n,
$$

where all powers are ordinary ideal powers in $R$.

## Depends on

- [Integer polynomials with all values divisible by a prime power](prime-power-value-ideal.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- [Generators of the fixed-divisor ideal at the first power](first-power.md)
- [Chinese remainder theorem as an algebra isomorphism](../../../../RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)

## Proof

For distinct indices $j,k$, the sum $M_j+M_k$ contains $p$ and $(X-k)-(X-j)=j-k$. These integers are coprime because $0<|j-k|<p$, so there are $u\in M_j$ and $v\in M_k$ with $u+v=1$. In the expansion of $(u+v)^{2n-1}=1$, every term contains at least $n$ factors of $u$ or at least $n$ factors of $v$. Thus $M_j^n+M_k^n=R$.

The first-power decomposition gives $I_p=\bigcap_{j=0}^{p-1}M_j$. This intersection equals the product by pairwise comaximality. Raising the product to the $n$-th power gives the product of the powers, which again equals their intersection by pairwise comaximality.

## Sources

- G. Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/html/1304.7450v3), *Journal of Algebra* 398 (2014), 227–242. See arXiv:1304.7450v3, §2, Lemma 2.2 and Theorem 2.1, for the first-power decomposition, and §3, the comaximality discussion after equation (4) and the proof of Corollary 3.1, p. 11, for the power factorization.
