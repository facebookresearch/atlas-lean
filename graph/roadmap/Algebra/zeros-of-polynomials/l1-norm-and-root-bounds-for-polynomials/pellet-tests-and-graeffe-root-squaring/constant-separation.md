# Fixed separation factors guarantee success after Graeffe iteration

Let $F\in\mathbb C[X]$ have degree $n\ge2$ and leading coefficient $a_n$ with $1/4<|a_n|\le1$. Let $m\in\mathbb C$, $r>0$, and $\Delta=\{z\in\mathbb C:|z-m|<r\}$. Fix an integer $k\in\{0,\ldots,n\}$, and put $\rho_1=2\sqrt{2}/3$ and $\rho_2=4/3$.

Suppose the open disks of radii $\rho_1r$ and $\rho_2r$ centered at $m$ contain the same multiset of roots of $F$, of cardinality $k$ counting multiplicity. Then the Graeffe–Pellet test $T_k^G(\Delta,3/2,F)$ succeeds. Explicitly, put $N=\lceil\log_2(1+\log_2 n)\rceil+5$, and write the $N$-th Graeffe iterate of $F(m+rX)$ as $G(X)=\sum_{i=0}^{n}g_iX^i$. Then

$$
|g_k|>\frac32\sum_{\substack{0\le i\le n\\i\ne k}}|g_i|.
$$

The separation factors do not depend on $n$; the number of iterations does. The assertion includes $k=0$ and $k=n$.

## Depends on

- [Two concentric disks isolating a root cluster](isolating-disks.md)
- [Pellet’s test after shifting and squaring the roots](graeffe-test.md)

## Proof depends on

- [Graeffe iteration reaches the unaccelerated Pellet separation radii](graeffe-pellet-separation-radii.md)
- [Power-of-two normalization preserves the Pellet test](pellet-normalization-invariance.md)
- [A separated root cluster passes the unaccelerated test](unaccelerated-separation.md)

## Proof sketch

The open unit disk is $(1/(16n),16n^4)$-isolating for the transformed cluster of $G$. The shift and iteration preserve the degree but need not preserve the leading-coefficient normalization. Normalize $G$ by a power of two and apply the unaccelerated separation criterion at the unit disk with comparison factor $3/2$. The scalar does not change the root multiset or the strict comparison, so the original iterate $G$ passes as well.

## Remarks

The citation is to version 4 of the arXiv preprint, not the journal version.

## Sources

- R. Becker, M. Sagraloff, V. Sharma, and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4) (2016), §3.2, Lemma 1(a), equations (6)–(7), and Algorithm 2, pp. 14–15; Corollary 1, p. 13; leading-coefficient normalization following equation (1), p. 4.
