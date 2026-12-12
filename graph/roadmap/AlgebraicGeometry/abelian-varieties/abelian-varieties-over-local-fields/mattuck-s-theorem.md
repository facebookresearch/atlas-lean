# Mattuck's theorem: the points of an abelian variety over a p-adic field contain an open subgroup isomorphic to $\mathcal O_K^d$

This node is still to be broken down. Let $K$ be a finite extension of $\mathbb{Q}_p$ with ring of integers
$\mathcal O_K$, and $A$ an [abelian variety](../abelian-schemes/abelian-scheme.md) over $K$ of dimension $d$, with $A(K)$
given the topology defined by that of $K$. Then $A(K)$ contains an open subgroup of finite index isomorphic to
$\mathcal O_K^d$. Therefore $A(K) = A(K)^\wedge$, the completion of $A(K)$ with respect to its open subgroups of finite
index, and for every integer $n \ge 1$

$$\frac{\# \bigl(A(K)/nA(K)\bigr)}{\# A(K)_n} = (\mathcal O_K : n\mathcal O_K)^d,$$

where $A(K)_n$ is the kernel of multiplication by $n$ on $A(K)$.

## Expansion

A good expansion has pages for:

- the existence of the open subgroup, which Milne derives from the theory of the logarithm, citing Mattuck, 1955, and
  Tate, 1967b, pp. 168–169;
- the two consequences, $A(K) = A(K)^\wedge$ and the formula for $\#(A(K)/nA(K)) / \# A(K)_n$, which Milne calls obvious
  from it.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over a field

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, §3, Lemma 3.3 and its proof, p. 41 (that $A(K)$ has an open subgroup of finite index isomorphic to
  $R^{\dim(A)}$, so that $A(K)$ equals its completion $A(K)^\wedge$ for the profinite topology, and the resulting formula
  for $[A(K)^{(n)}]/[A(K)_n]$ as $(R : nR)^{\dim(A)}$), in the situation of Theorem 3.2, p. 41 ($K$ of characteristic zero); §2,
  p. 26, where $K$ is a nonarchimedean local field with finite residue field and ring of integers $R$, and the completion
  $N^\wedge$ of a group with a topology induced from that of $K$ uses only its open subgroups of finite index; Notations
  and Conventions, p. vii, that such a local field is a finite extension of $\mathbb{Q}_p$ or of $\mathbb{F}_p((T))$, and the
  notations $M_m$, $M^{(m)}$ and $[M]$. Page numbers are those of the electronic version at that address (SHA-256
  2c6195ec76a974f3f336c77cb71cc3845b018aad2d43136716b3477a3bc5fb31), whose version history ends with the entry of
  1 July 2006 (minor corrections and reformatting for reprinting); the BookSurge paperback was not read.
- Milne attributes the logarithm to A. Mattuck, *Abelian varieties over p-adic ground fields*, Ann. of Math. 62 (1955),
  and to J. Tate, 1967b, pp. 168–169 (ADT p. 41).
