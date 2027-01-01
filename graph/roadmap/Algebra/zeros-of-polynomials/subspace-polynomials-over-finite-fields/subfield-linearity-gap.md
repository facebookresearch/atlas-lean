# Subfield linearity forces a coefficient gap of at least the subfield degree

**Lemma (Ben-Sasson et al., §III-B, consequence of Lemma 15 stated before Corollary 7).** Let $q$ be a prime power, let $k$ and $n$ be integers with $2<k<n$, and let $d$ be a positive integer dividing both $n$ and $k$. Let $V$ be a $k$-dimensional $\mathbb F_q$-subspace of $\mathbb F_{q^n}$ that is also a vector subspace over the subfield $\mathbb F_{q^d}$. Then the $\mathbb F_q$-coefficient gap of $V$ is at least $d$: if $i$ is the largest index $j<k$ for which $X^{q^j}$ has nonzero coefficient in $P_V(X)=\prod_{v\in V}(X-v)$, then $k-i\ge d$.

**Proof.** Write $P_V(X)=\sum_{j=0}^k a_j X^{q^j}$ with $a_k=1$. For each nonzero $c\in\mathbb F_{q^d}$, multiplication by $c$ permutes $V$. The root product has $q^k$ factors, so

$$P_V(cX)=c^{q^k}\prod_{v\in V}(X-c^{-1}v)=c^{q^k}P_V(X)=cP_V(X).$$

The last equality follows from $c^{q^d}=c$ and $d\mid k$. Comparing coefficients gives $c^{q^j}=c$ for every nonzero $c\in\mathbb F_{q^d}$ whenever $a_j\ne0$. For $j>0$, taking $c$ to generate the multiplicative group of $\mathbb F_{q^d}$ gives $q^d-1\mid q^j-1$. Since $\gcd(q^d-1,q^j-1)=q^{\gcd(d,j)}-1$, it follows that $d\mid j$. The index $j=0$ is also divisible by $d$.

The root $0$ occurs once in the root product, so $a_0\ne0$: otherwise $X^2$ would divide $P_V$. Thus a largest nonleading index $i$ with nonzero coefficient exists, including when $d=k$. Since $i$ and $k$ are both multiples of $d$ and $i<k$, we have $i\le k-d$.

## Depends on

- [The gap between the two highest nonzero Frobenius exponents](coefficient-gap.md)
- [The monic polynomial attached to a finite-field subspace](root-product.md)
- [Splitting with simple roots characterizes subspace polynomials](simple-splitting.md)
- [The coefficient of the linear term tests simplicity](linear-coefficient-criterion.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), IEEE Trans. Inform. Theory 62 (2016), 1157–1165; arXiv:1404.7739v3, §II, Definition 1 and the root-product discussion following it, Definition 2 and Lemma 1, p. 3; Definition 3, p. 4; Lemma 5, p. 5; proof of Lemma 7, p. 6; §III, proof of Lemma 9, p. 7; §III-B, Remark 4, p. 10, and Lemma 15 and the sentence preceding Corollary 7, p. 11.
