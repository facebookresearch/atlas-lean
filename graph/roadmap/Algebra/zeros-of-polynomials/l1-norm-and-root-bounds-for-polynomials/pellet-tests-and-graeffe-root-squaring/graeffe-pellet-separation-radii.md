# Graeffe iteration reaches the unaccelerated Pellet separation radii

Let $F\in\mathbb C[X]$ have degree $n\ge2$. Let $m\in\mathbb C$, $r>0$, $k\in\{0,\ldots,n\}$, and $\Delta=\{z\in\mathbb C:|z-m|<r\}$. Put $\rho_1=2\sqrt{2}/3$, $\rho_2=4/3$, and $N=\lceil\log_2(1+\log_2 n)\rceil+5$. Suppose that the concentric open disks of radii $\rho_1r$ and $\rho_2r$ contain the same multiset of $k$ roots of $F$, counted with multiplicity. Let $G$ be the $N$-th Graeffe iterate of $F(m+rX)$.

Then $G$ has degree $n$, and its root list can be ordered so that the first $k$ roots have modulus less than $1/(16n)$ and the remaining $n-k$ roots have modulus greater than $16n^4$. In particular, the open unit disk is $(1/(16n),16n^4)$-isolating for the transformed cluster of $G$.

## Depends on

- [Two concentric disks isolating a root cluster](isolating-disks.md)
- [The Graeffe transform from even and odd coefficients](graeffe-transform.md)

## Proof depends on

- [The roots and leading coefficient after Graeffe iteration](roots-after-squaring.md)

## Proof sketch

Write $A=1+\log_2 n$ and $d=2^N$. Since $A\ge2$ and $d\ge32A$, we have $d/12\ge A+3$ and $d/3\ge4A$. The inequalities $(9/8)^6>2$ and $(4/3)^3>2$ give

$$
\rho_1^d<2^{-d/12}\le 2^{-(A+3)}=\frac{1}{16n},
\qquad
\rho_2^d>2^{d/3}\ge 2^{4A}=16n^4.
$$

List the roots of $F$ with multiplicity, putting the $k$ inner roots first. Translation and scaling send each root $z$ to $(z-m)/r$. The Graeffe root formula then gives the list of roots of $G$ by raising each entry to the power $d$, retaining all entries when images coincide. Before exponentiation, the first $k$ moduli are less than $\rho_1$ and the others are at least $\rho_2$: equality at the outer radius is allowed because the disk is open. The two estimates give the claimed strict bounds after exponentiation.

## Remarks

The citation is to version 4 of the arXiv preprint, not the journal version.

## Sources

- R. Becker, M. Sagraloff, V. Sharma, and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4) (2016), §3.2, Theorem 3 and Algorithm 1, p. 14; equations (6)–(7), Algorithm 2, and the proof of Lemma 1(a), pp. 14–15.
