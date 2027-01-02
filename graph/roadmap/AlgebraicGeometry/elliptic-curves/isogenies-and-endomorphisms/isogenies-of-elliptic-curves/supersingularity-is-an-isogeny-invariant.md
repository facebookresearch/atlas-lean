# Supersingularity is an isogeny invariant

If two elliptic curves over an algebraic closure of a prime field are related by a nonzero isogeny, both are supersingular or neither is.

Let $p$ be a prime, $\bar{\mathbb{F}}_p$ an algebraic closure of $\mathbb{F}_p$, and $\varphi\colon E_1\to E_2$ a nonzero [isogeny](isogeny-of-elliptic-curves.md) of elliptic curves over $\bar{\mathbb{F}}_p$. Then $E_1$ is [supersingular](../../elliptic-curves-over-finite-fields/supersingular-elliptic-curves/is-supersingular.md) if and only if $E_2$ is.

## Depends on

- [Isogeny of elliptic curves](isogeny-of-elliptic-curves.md)
- [Supersingular elliptic curves](../../elliptic-curves-over-finite-fields/supersingular-elliptic-curves/is-supersingular.md)

## Proof depends on

- [In positive characteristic, every nonzero isogeny is a separable isogeny after a power of Frobenius](frobenius-factorization-of-an-isogeny.md)
- [The kernel of a nonzero isogeny has order its separable degree](kernel-order-equals-separable-degree.md)
- [Degrees of isogenies multiply under composition](degree-is-multiplicative.md)
- [Multiplication by m has degree m squared](degree-of-multiplication-by-m.md), for $[p]$ being a nonzero isogeny
- [Isogeny of elliptic curves](isogeny-of-elliptic-curves.md), for isogenies as homomorphisms: $[n]\circ\varphi=\varphi\circ[n]$ for every integer $n$

## Proof sketch

The argument works over any field $k$ of characteristic $p$. Let $\bar k$ be an algebraic closure of $k$, let $\varphi\colon E_1\to E_2$ be a nonzero isogeny of elliptic curves over $k$, and write $E[p]$ for the group of the points $P\in E(\bar k)$ with $pP=0$. As $\varphi$ is a homomorphism, $[p]_{E_2}\circ\varphi=\varphi\circ[p]_{E_1}$, and all these maps are nonzero isogenies. Their separable degrees multiply, so

$$
\deg_s[p]_{E_2}\cdot\deg_s\varphi=\deg_s\varphi\cdot\deg_s[p]_{E_1},
$$

and cancelling the positive integer $\deg_s\varphi$ gives $\deg_s[p]_{E_2}=\deg_s[p]_{E_1}$. The kernel of $[p]$ has $\deg_s[p]$ points over $\bar k$, so $\#E_1[p]=\#E_2[p]$, and $E_1[p]=0$ if and only if $E_2[p]=0$. For $k=\bar{\mathbb{F}}_p$ this is the statement. For an arbitrary $k$ it is the same statement with *supersingular* meaning $E[p]=0$, as in Theorem 14.2 of Sutherland's notes.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2019, [Lecture 14: Ordinary and supersingular elliptic curves](https://math.mit.edu/classes/18.783/2019/LectureNotes14.pdf), Theorem 14.2.
- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2022, [Lecture 13: Ordinary and supersingular elliptic curves](https://math.mit.edu/classes/18.783/2022/LectureNotes13.pdf), Theorem 13.2.
- John Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), [doi:10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4); numbers from the author's corrected edition v.1.0.7u, [author's copy](https://jvoight.github.io/quat-book.pdf), the paragraph before Lemma 42.1.11.
- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, [Spring 2021](https://math.mit.edu/classes/18.783/2021/), Lecture 5, "Isogeny kernels and division polynomials", Theorem 5.8 and Corollary 5.10, and Lecture 6, "Torsion subgroups and endomorphism rings", Proposition 6.5 (an isogeny commutes with $[n]$).
