# The finite group scheme of n-th roots of the powers of a unit

Let $R$ be a commutative ring, $u\in R^\times$ and $n\ge1$. For a commutative $R$-algebra $A$ let $\mathbb Z(A)$ be the group of the locally constant functions $\operatorname{Spec}A\to\mathbb Z$. For $b\in\mathbb Z(A)$ let $u^b\in A^\times$ be the unit that is $u^i$ on the open and closed part of $\operatorname{Spec}A$ where $b=i$: the function $b$ takes finitely many values, $A$ is the product of the rings $A_i$ of these parts, and $u^b$ has the component $u^i$ in $A_i$. Put

$$
H_{u,n}(A)=\{(z,b)\in A^\times\times\mathbb Z(A):z^n=u^b\}\big/\{(u^c,nc):c\in\mathbb Z(A)\}.
$$

This is a functor from commutative $R$-algebras to commutative groups. It is represented by the scheme

$$
\coprod_{i=0}^{n-1}\operatorname{Spec}R[x]/(x^n-u^i).
$$

So $H_{u,n}$ is a commutative finite locally free group scheme over $R$ of rank $n^2$, and it is annihilated by $n$. If $n$ is invertible in $R$, then it is finite étale over $R$.

If $\operatorname{Spec}A$ is connected and not empty, for instance if $A$ is a field, then $\mathbb Z(A)=\mathbb Z$, and $H_{u,n}(A)$ is the group of the pairs $(z,b)$ with $b\in\mathbb Z$ and $z^n=u^b$, modulo the powers of $(u,n)$.

## Depends on

- [Finite locally free group schemes and Cartier duality](../../abelian-varieties/deformations-and-p-divisible-groups/finite-locally-free-group-schemes-and-cartier-duality.md), for finite locally free group schemes and their rank

## Proof depends on

- [Idempotents and clopen subsets of the prime spectrum](../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotents-and-clopen-subsets.md), for the decomposition of $A$ that belongs to a locally constant function
- [Adjoining an n-th root of a unit is finite étale when n is invertible](../../../RingTheory/algebras-and-differentials/etale-unramified-and-quasi-finite-algebras/etale-and-finite-x-pow-sub-c-of-is-unit.md), for the last assertion

## Expansion

- Source check: compare with the group scheme $T[N]$ over $\mathbb Z[q,q^{-1}]$ in the book cited below, where $u=q$ and $n=N$.

## Sources

- N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies 108, Princeton University Press, 1985, Section 8.7, for the group schemes $T[N]$, as background. The statement in this form and its proof are derived here.
