# Stability of Blaschke zeros from boundary angular-speed moments

For a **finite Blaschke product** of degree $d\ge1$, write $A=(a_1,\ldots,a_d)$ for its zeros in the open unit disc, counted with multiplicity and in no prescribed order. Write $B_A(e^{it})=e^{i\beta(t)}$ with a continuous real lift of the boundary argument. From its angular speed take the moments

$$
 s_k(A)=\frac1{2\pi}\int_0^{2\pi}e^{ikt}\beta'(t)\,dt,\qquad 0\le k\le d.
$$

Then $s_0=d$ and $s_k=\sum_{j=1}^d a_j^k$ for $1\le k\le d$. For any proposed $s_1,\ldots,s_d\in\mathbb C$, put $c_0=1$ and compute

$$
 c_l=-\frac1l\sum_{k=1}^l c_{l-k}s_k,\qquad P(z)=z^d+c_1z^{d-1}+\cdots+c_d.
$$

The proposed moments occur for a product of degree $d$ **if and only if** every root of $P$ lies in the open unit disc. Those roots, with their multiplicities, recover the product up to one unimodular constant. Even if $d$ is known, stopping the consecutive moments at $d-1$ does not suffice in general.

For two feasible multisets $A,A'$ of the same degree, let

$$
 \epsilon=\max_{1\le k\le d}|s_k(A)-s_k(A')|,\qquad
 D(A,A')=\min_{\pi\in S_d}\max_{1\le j\le d}|a_j-a'_{\pi(j)}|.
$$

There is a finite constant depending only on $d$ such that $D(A,A')\le C(d)\epsilon^{1/d}$. Near any fixed reference multiset $A_0$ whose largest zero multiplicity is $m$, there is a **pairwise** bound $D(A,A')\le C(A_0)\epsilon^{1/m}$ for $A,A'$ in a neighborhood of $A_0$. No larger local exponent works, even when one of the two inputs is $A_0$ itself. Thus recovery is locally Lipschitz at simple zeros, and the uniform exponent $1/d$ cannot be improved.

## Depends on

- [Blaschke products](blaschke-product.md): here the product is $B_A(z)=\gamma\prod_j(z-a_j)/(1-\bar a_jz)$, with $|\gamma|=1$; a zero at the origin contributes a factor $z$. The usual unimodular normalizations of individual nonzero factors only alter $\gamma$. All products in the statement are finite and holomorphic on a neighborhood of the closed disc.
- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): use probability arclength on the boundary. The positive sign in $e^{ikt}$ means $s_k$ picks out the Fourier coefficient at frequency $-k$. Reversing that sign would conjugate the recovered power sums.

## Proof depends on

- [Blaschke factors](blaschke-factor.md)
- [The Poisson kernel has average one](../../../potential-theory/poisson-integral-formula-on-a-disc/circle-average-poisson-kernel.md)
- [Newton's identities for absolutely summable sequences](../../../sequences-and-series/power-series/newton-s-identities-for-summable-sequences/ramanujan-part1-ch3-entry11-corollary-ne-2.md)
- [Rouché's theorem on a disc](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)

## Expansion

A good expansion links:

- a page defining finite Blaschke products of degree $d$, the finite analogue of [Blaschke products](blaschke-product.md);
- a page defining the matching distance $D(A,A')$ between two multisets of $d$ complex numbers;
- a page for the boundary angular speed of a finite Blaschke product, $\beta'(t)=\sum_j(1-|a_j|^2)/|e^{it}-a_j|^2$;
- a page for the Fourier expansion of the Poisson kernel of the disc (Ivrii, *Partial Differential Equations*, §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229);
- a page for the bound $\sup_{|z|\le2}|P_A-P_{A'}|\le H_d\epsilon$ on the monic polynomials with zeros $A,A'$ in the unit disc, from the power-sum differences;
- a page for the root-counting lemma: along $P_0+t(P_1-P_0)$, $0\le t\le1$, with all roots in a fixed finite union of closed discs, each connected component holds as many roots of $P_0$ as of $P_1$;
- a page for the root-of-unity splitting of an $m$-fold zero and its power-sum changes, which gives the sharpness of the exponents.

## Sources

The main result is derived here.
