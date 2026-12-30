# The isogenies between two elliptic curves form an abelian group

The pointwise sum of two isogenies is again an isogeny. With this sum the isogenies from one elliptic curve to another form an abelian group, and composition distributes over it.

Let $E$ and $E'$ be elliptic curves over a field $k$ with algebraic closure $\bar k$, and let $\operatorname{Hom}_k(E,E')$ be the set of [isogenies](isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md) $E\to E'$ over $k$, the zero isogeny included.

1. For $\varphi,\psi\in\operatorname{Hom}_k(E,E')$ there is exactly one $\varphi+\psi\in\operatorname{Hom}_k(E,E')$ with $(\varphi+\psi)(P)=\varphi(P)+\psi(P)$ for every $P\in E(\bar k)$, where the sum on the right is taken in the group $E'(\bar k)$.
2. With this addition $\operatorname{Hom}_k(E,E')$ is an abelian group. Its neutral element is the zero isogeny, and the negative of $\varphi$ is $[-1]\circ\varphi$, that is, $P\mapsto-\varphi(P)$.
3. For $\varphi,\psi\in\operatorname{Hom}_k(E,E')$ and isogenies $\rho\colon E_0\to E$ and $\chi\colon E'\to E''$ of elliptic curves over $k$, $(\varphi+\psi)\circ\rho=\varphi\circ\rho+\psi\circ\rho$ and $\chi\circ(\varphi+\psi)=\chi\circ\varphi+\chi\circ\psi$.

In particular $\operatorname{End}_k(E)=\operatorname{Hom}_k(E,E)$ is a ring, with composition as multiplication and $[1]$ as identity.

## Depends on

- [Isogeny of elliptic curves](isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md), for isogenies over $k$, the zero isogeny and the maps $[m]$

## Proof depends on

- [Isogeny of elliptic curves](isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md), for isogenies as homomorphisms on geometric points
- [The principal polarization of an elliptic curve](../principal-polarization-of-an-elliptic-curve.md), its item 1, for the group law of $E'$ as a morphism over $k$

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; read as the author's extended and corrected version 2.0 of Chapter 9, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, in its numbering and page numbers: Lemma 9.6.6, p. 173 (the group $\operatorname{Hom}_k(E,E')$ and the ring $\operatorname{End}_k(E)$), with Definition 9.6.1, p. 172 (the zero isogeny and $-\varphi$).
- A. V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021, Lecture 6, "Torsion subgroups and endomorphism rings": Section 6.2, pp. 2–3 (the abelian group of homomorphisms, whose equality is tested on geometric points, and the distributivity of composition), and Definition 6.13 with the verification after Warning 6.14, p. 6 (the endomorphism ring).
