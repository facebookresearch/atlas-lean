# Kernel of an isogeny after precomposition by an automorphism

**Lemma (cf. Galbraith, Exercise 25.1.1).** Let $E$ and $E'$ be elliptic curves over a field $k$, let $\varphi\colon E\to E'$ be a separable isogeny over $k$, and let $\lambda\colon E\to E$ be an automorphism over $k$ fixing the origin. Taking kernels on points over an algebraic closure of $k$, one has

$$
\ker(\varphi\circ\lambda)=\lambda^{-1}(\ker\varphi).
$$

In particular, $\varphi\circ\lambda$ and $\varphi$ have the same kernel exactly when $\lambda$ preserves $\ker\varphi$ as a subgroup.

## Depends on

- [Isogeny of elliptic curves](../isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)
- [Automorphism groups of elliptic curves](../endomorphism-rings-and-complex-multiplication/automorphism-group-of-an-elliptic-curve.md)

## Expansion

This formula makes explicit the second part of Galbraith's Exercise 25.1.1 (p. 546), which asks why precomposition need not preserve the kernel. A point $P$ on $E$ is killed by $\varphi\circ\lambda$ exactly when $\lambda(P)$ is killed by $\varphi$. Thus the kernel is the inverse image under $\lambda$. Since $\lambda$ is bijective, this inverse image equals $\ker\varphi$ exactly when $\lambda(\ker\varphi)=\ker\varphi$.

## Sources

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012), [extended and corrected Chapter 25, version 2.0](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch25.pdf), §25.1, Exercise 25.1.1, p. 546 (precomposition clause).
