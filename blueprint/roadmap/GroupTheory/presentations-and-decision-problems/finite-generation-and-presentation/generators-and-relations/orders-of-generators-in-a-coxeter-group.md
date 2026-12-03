# Generators of a Coxeter group are distinct involutions and their products have the prescribed orders

Let $M=(m_{ij})$ be a Coxeter matrix on a set $B$ and let $W(M)$ be its Coxeter group with generators $s_i$. Then:

1. the map $B\to W(M)$, $i\mapsto s_i$, is injective;
2. each $s_i$ has order exactly $2$;
3. for $i\ne j$, the product $s_is_j$ has order exactly $m_{ij}$ when $m_{ij}\ge2$, and infinite order when $m_{ij}=0$ (the case $m_{ij}=\infty$).

## Depends on

- [Coxeter matrix, Coxeter group and Coxeter system](coxeter-system.md)
- [Order of an element of a group](../../../orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

- [Homomorphisms out of a presented group (von Dyck's theorem)](universal-property-of-presented-groups.md)

Further prerequisites to separate are described under Expansion.

## Expansion

Separate the sign homomorphism $W(M)\to\{\pm1\}$ (part 2); the geometric representation on $\bigoplus_{i\in B}\mathbb{R}e_i$ with the bilinear form $B(e_i,e_j)=-\cos(\pi/m_{ij})$ (and $-1$ for $m_{ij}=\infty$) and its reflections $\sigma_i$ (Milne, proof of Theorem 2.16); positive definiteness or semidefiniteness of the form on $\mathbb{R}e_i\oplus\mathbb{R}e_j$ (Milne, Lemma 2.17); and the order of $\sigma_i\sigma_j$ on that plane (Milne, Lemma 2.18).

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025), [author-hosted notes](https://www.jmilne.org/math/CourseNotes/GT.pdf), Chapter 2, Theorem 2.16 with Lemmas 2.17 and 2.18.
