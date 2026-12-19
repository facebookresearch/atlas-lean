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

There is a finite constant depending only on $d$ such that $D(A,A')\le C(d)\epsilon^{1/d}$. Near any fixed reference multiset $A_0$ whose largest zero multiplicity is $m$, there is a **pairwise** bound $D(A,A')\le C(A_0)\epsilon^{1/m}$ for $A,A'$ in a neighborhood of $A_0$. Explicit constants and a neighborhood are given below. No larger local exponent works, even when one of the two inputs is $A_0$ itself. Thus recovery is locally Lipschitz at simple zeros, and the uniform exponent $1/d$ cannot be improved.

## Depends on

- [Blaschke products](blaschke-product.md): here the product is $B_A(z)=\gamma\prod_j(z-a_j)/(1-\bar a_jz)$, with $|\gamma|=1$; a zero at the origin contributes a factor $z$. The usual unimodular normalizations of individual nonzero factors only alter $\gamma$. All products in the statement are finite and holomorphic on a neighborhood of the closed disc.
- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): use probability arclength on the boundary. The positive sign in $e^{ikt}$ means $s_k$ picks out the Fourier coefficient at frequency $-k$. Reversing that sign would conjugate the recovered power sums.

## Proof depends on

- [Blaschke factors](blaschke-factor.md): on $|z|=1$ each factor has modulus one and logarithmic differentiation gives $zB_A'(z)/B_A(z)=\sum_j(1-|a_j|^2)/|z-a_j|^2$. Indeed $1-\bar a z=z\overline{(z-a)}$ there. Differentiation along $z=e^{it}$ identifies this real positive sum with $\beta'(t)$, independent of the chosen lift and of $\gamma$.
- [The Poisson kernel has average one](../../../potential-theory/poisson-integral-formula-on-a-disc/circle-average-poisson-kernel.md): each summand is the disc Poisson kernel in the normalization of mean one. Its absolutely uniformly convergent series in $t$ is $1+\sum_{k\ge1}(a^ke^{-ikt}+\bar a^ke^{ikt})$: sum the geometric series with ratio $a e^{-it}$ and its conjugate. This includes $a=0$, for which only the constant term remains. Integrating the finite sum of kernels against each exponential proves the moment formulas.
- [Newton's identities for absolutely summable sequences](../../../sequences-and-series/power-series/newton-s-identities-for-summable-sequences/ramanujan-part1-ch3-entry11-corollary-ne-2.md): let $P_A(z)=\prod_i(z-a_i)$ and $Q_A(w)=\prod_i(1-a_iw)=\sum_{l=0}^d c_l w^l$. The identity $-wQ_A'(w)/Q_A(w)=\sum_{k\ge1}s_k(A)w^k$ near zero gives precisely the stated triangular recursion by coefficient comparison. Conversely, if the reconstructed monic polynomial has all roots in the disc, form their Blaschke product. Its coefficient vector is the prescribed one. In the $l$th recursion the term with $k=l$ has coefficient $c_0=1$, so induction shows its power sums are exactly the proposed samples. Zeros and multiplicities fix all factors except $\gamma$. For insufficiency at degree $d-1$, compare $d$ zeros at zero with the $d$ roots of $z^d=h^d$ for any $0<h<1$: both have degree $d$, and the first $d-1$ power sums vanish in both cases.

For the coefficient estimates set $L_0=0$, $L_l=(2^d+d\sum_{i=0}^{l-1}L_i)/l$ for $1\le l\le d$, and $H_d=\sum_{l=1}^d 2^{d-l}L_l$. Since the roots are in the disc, $|s_k(A)|\le d$ and $|c_l(A)|\le\binom dl$, for both inputs. Subtract the two recursions, bounding the terms with changed coefficients by $d\sum_{i<l} L_i\epsilon$ and those with changed moments by $\epsilon\sum_{i<l}\binom di\le2^d\epsilon$. Induction gives $|c_l(A)-c_l(A')|\le L_l\epsilon$, hence $|P_A-P_{A'}|\le H_d\epsilon$ on $|z|\le2$.
- [Rouché's theorem on a disc](../../cauchy-theory/rouch-s-theorem/rouche-closed-ball.md): if $\epsilon=0$, exact recovery gives $D=0$. Otherwise set $r=(H_d\epsilon)^{1/d}$ and consider the monic polynomials $P_t=P_A+t(P_{A'}-P_A)$, $0\le t\le1$. When $r<1$, on $|z|=2$ one has $|P_A|>1$ and $|P_t-P_A|<1$. All $d$ roots of every $P_t$ therefore lie in $|z|<2$. At such a root $z$, $\prod_i|z-a_i|=|P_A(z)|\le r^d$, so $z$ belongs to the union of the closed radius-$r$ discs about the $a_i$.

Counts in each connected component of this fixed union are unchanged throughout $0\le t\le1$. Indeed choose disjoint open neighborhoods of its finitely many components. At any $t_0$, surround the distinct roots of $P_{t_0}$ by disjoint small circles inside the appropriate neighborhoods. Each circle can be chosen with no boundary zero. For $t$ near $t_0$, Rouché on those circles preserves the enclosed counts with multiplicities, which already total $d$. All roots remain in the fixed union, so the count in each component is locally constant in $t$, hence constant. A component made of at most $d$ intersecting discs in chains has diameter at most $2dr$ (follow a chain without repetitions). We can pair the two multisets arbitrarily within each component, preserving every multiplicity. If $r\ge1$ the trivial bound $D\le2$ suffices instead. This gives the uniform constant $C(d)=2dH_d^{1/d}$.

For the local estimate, write the distinct points of $A_0$ as $\alpha_i$ with multiplicities $m_i$, and set $m=\max_i m_i$. Put $\delta=\min(1,\min_{i\ne j}|\alpha_i-\alpha_j|/8)$, taking $\delta=1$ for a single center. Take the neighborhood $D(A,A_0)<\delta$. Each such multiset has exactly $m_i$ entries in the disc about $\alpha_i$ of radius $\delta$. Put $\epsilon_*=\delta^d/H_d\le1$. For $0<\epsilon<\epsilon_*$, $r<\delta$, so each root of every $P_t$ lies within $2\delta$ of one center $\alpha_i$. Every entry of $A$ in another cluster is at least $5\delta$ away from that root. At the root, the product estimate thus yields

$$
 \min_{a_j\,\text{in cluster }i}|z-a_j|\le r_i=
 \left(H_d\epsilon\,/\,\delta^{d-m_i}\right)^{1/m_i}<\delta.
$$

Use the fixed union of these smaller discs about the entries of $A$, of radius $r_i$ in cluster $i$. The clusters cannot meet, the component counts are preserved by the same circle argument, and each component in cluster $i$ has diameter at most $2m_i r_i$. Since $\epsilon<1$ and $m_i\le m$, this proves the pairwise estimate for small errors. For $\epsilon\ge\epsilon_*$ use $D\le2$. In particular one valid $C(A_0)$ is the larger of $2\epsilon_*^{-1/m}$ and $\max_i 2m_i (H_d/\delta^{d-m_i})^{1/m_i}$. The local constants do not require the zeros within a given cluster to be simple.

Finally fix a center $\alpha$ of multiplicity $m$ and replace only its $m$ copies by $\alpha+h e^{2\pi i l/m}$, $0\le l<m$. Choose $0<h<\min(\delta,1-|\alpha|)$. The new multiset has matching distance exactly $h$ from $A_0$: the indicated matching attains $h$, and each of the displaced zeros has distance at least $h$ from every old zero. The change in the $k$th power sum equals $m\sum_{1\le l\le k/m}\binom{k}{lm}\alpha^{k-lm}h^{lm}$ by binomial expansion and cancellation of the other roots of unity. It vanishes for $k<m$, is $mh^m$ for $k=m$, and is bounded in modulus by $m2^d h^m$ for all $k\le d$. Consequently any local bound with exponent greater than $1/m$ would force $h=o(h)$. Taking all $d$ zeros at zero also proves sharpness of the uniform exponent.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=238), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229, for the Poisson kernel on a disc and its angular Fourier expansion. The boundary-speed inverse problem, the moment tests and the multiplicity-preserving matching estimates with their sharp exponents are deductions here.
