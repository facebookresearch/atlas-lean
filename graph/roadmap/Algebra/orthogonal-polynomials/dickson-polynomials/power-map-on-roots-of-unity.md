# The power map on roots of unity in finite characteristic

**Lemma (Bluher, §2, Lemma 2.2, p. 6).** Let $\mathbb F_q$ have characteristic $p$, let $d,n\ge1$ with $p\nmid d$, and put $g=\gcd(d,n)$. For a positive integer $m$, write $\mu_m=\{u\in\overline{\mathbb F}_q^\times:u^m=1\}$, where $\overline{\mathbb F}_q$ is an algebraic closure of $\mathbb F_q$. The map $u\mapsto u^n$ sends $\mu_d$ onto $\mu_{d/g}$, and each element of $\mu_{d/g}$ has exactly $g$ preimages in $\mu_d$.

**Proof.** If $u^d=1$, then $(u^n)^{d/g}=(u^d)^{n/g}=1$. Conversely, for $b\in\mu_{d/g}$, take a $g$th root $c$ of $b$ in the algebraic closure. Then $c^d=b^{d/g}=1$. Choose integers $r,s$ with $rn+sd=g$. Since $c^d=1$, one has $(c^r)^n=c^g=b$, with $c^r\in\mu_d$. The map is a surjective group homomorphism between groups of orders $d$ and $d/g$, so its kernel and all its fibers have size $g$.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)

## Sources

- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v2), arXiv:1707.06877v2 (31 January 2018), §2, equation (9) and the group-order fact following it, p. 5, and Lemma 2.2, p. 6. Published in *Finite Fields and Their Applications* 76 (2021), article 101899.
