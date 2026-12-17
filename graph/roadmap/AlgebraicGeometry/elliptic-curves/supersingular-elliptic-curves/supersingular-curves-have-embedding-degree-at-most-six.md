# Supersingular curves have small embedding degree

For a supersingular elliptic curve over $\mathbb{F}_q$ there is $m\in\{1,2,3,4,6\}$ with $\pi_q^m=[s]$ for an integer $s$ such that the exponent of $E(\mathbb{F}_q)$ divides $q^m-1$; hence every prime $r\mid\#E(\mathbb{F}_q)$ has $r\mid q^m-1$, and the least $k\ge1$ with $r\mid q^k-1$ is at most $6$.

**Theorem.** Let $q=p^n$ with $p$ prime and let $E$ be a supersingular elliptic curve over $\mathbb{F}_q$, with $q$-power Frobenius endomorphism $\pi_q$. There are $m\in\{1,2,3,4,6\}$ and $s\in\mathbb{Z}$ such that $\pi_q^m=[s]$ in $\operatorname{End}(E)$ and the exponent of the group $E(\mathbb{F}_q)$ divides $q^m-1$. The value of $m$ obtained from the trace of $\pi_q$ can be taken in $\{1,2\}$ unless $q$ is a square ($m=3$), a power of $2$ ($m=4$) or a power of $3$ ($m=6$). Consequently every prime $r$ dividing $\#E(\mathbb{F}_q)$ satisfies $r\ne p$ and $r\mid q^m-1$, so the least $k\ge1$ with $r\mid q^k-1$ is at most $6$.

## Depends on

- [Supersingular elliptic curves](is-supersingular.md)
- [Embedding degree](../../../ComputerScience/cryptography/public-key/advanced-encryption-and-pairings/embedding-degree-and-pairing-attacks/embedding-degree.md)
- [Frobenius trace](../point-counts-and-frobenius-traces/frobenius-trace.md)

## Proof depends on


- [Waterhouse's theorem on Frobenius traces](../point-counts-and-frobenius-traces/exists-is-elliptic-frobenius-trace-eq-if.md)
- [Cauchy's theorem: a finite group whose order is divisible by a prime p has an element of order p](../../../GroupTheory/permutation-groups/symmetric-groups/cauchy-theorem-groups.md)
- [Supersingularity and divisibility of the Frobenius trace](../hasse-invariant-and-the-legendre-curve/supersingular-iff-frobenius-trace-divisible.md)
- [Cyclotomic divisibility of normalized supersingular Frobenius polynomials](supersingular-frobenius-cyclotomic-factors.md)
- [Supersingular curves have trivial prime-power torsion](pow-torsion.md)

## Expansion

The trace criterion gives $p\mid t$, and Waterhouse’s classification gives the trace cases used by the [cyclotomic divisibility lemma](supersingular-frobenius-cyclotomic-factors.md). For its choice of $m$, deduce that each complex root $\alpha$ of $P(T)=T^2-tT+q$ satisfies $(\alpha/\sqrt q)^{2m}=1$. Thus $\alpha^m$ is real, and the two roots have the same $m$th power: they are either complex conjugates or equal. This common value $s$ is integral because $m$ is even or $q$ is a square, and $s^2=q^m$.

The endomorphism argument requires the relation $\pi_q^2-[t]\pi_q+[q]=0$ in $\operatorname{End}(E)$. For distinct roots, use that $P(T)$ divides $T^m-s$ in $\mathbb{Z}[T]$ to obtain $\pi_q^m=[s]$. For the repeated-root cases $t=\pm2\sqrt q$, justify separately why $(\pi_q-[s])^2=0$ implies $\pi_q=[s]$: a nonzero elliptic-curve endomorphism is an isogeny, so its square cannot be zero.

The degree calculation is $\deg(\pi_q^m)=q^m=s^2$. Since $\pi_q$ fixes $E(\mathbb{F}_q)$ pointwise, the scalar relation makes $[s-1]$ annihilate that group. Its exponent therefore divides $s-1$ and hence $q^m-1$. Galbraith gives the scalar-power and exponent conclusion in Corollary 9.11.9 and leaves its proof as Exercise 9.11.10. Cauchy’s theorem puts each prime divisor $r$ of the group order among the divisors of the exponent, and trivial geometric $p$-power torsion rules out $r=p$. Thus the embedding degree is at most $m\le6$. The MOV/Frey–Rück reduction targets a field extension of small degree; this bound alone does not determine the cost of the finite-field discrete logarithm.

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Theorem 9.11.2, Lemma 9.11.8, Corollary 9.11.9 and Theorem 26.4.2.
