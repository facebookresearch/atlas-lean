# Dimension bound from generating periods and the isogeny invariant

Let $H$ be a complex [abelian variety](../abelian-schemes/abelian-scheme.md) with [period lattice](autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md) $\Omega_H \subset t_H$. Write $H$, up to an isogeny, meaning a surjective homomorphism with finite kernel, as $\prod_{i=1}^t H_i^{r_i}$ with each $H_i$ simple, having no nonzero proper abelian subvariety, and pairwise non-isogenous by [Poincaré's complete reducibility theorem](complete-reducibility/poincare-reducibility.md), and define

$$\nu(H) = \sum_{i=1}^t \frac{2(\dim H_i)^2}{\operatorname{rk}_{\mathbb{Z}} \operatorname{End}_{\mathbb{C}}(H_i)}.$$

Let $S \subset \Omega_H$ be a finite subset, and suppose that $S \not\subset \Omega_{H'}$ for every strict abelian subvariety $H'$ of $H$. Then

$$\dim H \le \operatorname{Card}(S)\,\nu(H).$$

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md)
- [The exponential and the lattice of periods of a complex abelian variety](autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md)
- [Poincaré's complete reducibility theorem](complete-reducibility/poincare-reducibility.md)

## Proof depends on

- [Poincaré's complete reducibility theorem](complete-reducibility/poincare-reducibility.md)

## Expansion

- Define a simple complex abelian variety as a nonzero complex abelian variety with no nonzero proper abelian subvariety (used without definition in Gaudron and Rémond 2014, §8, Lemme 8.1, pp. 2091–2092).
- Prove that $\nu(H)$ depends only on the isogeny class of $H$ and satisfies $\nu(A) \le \nu(B)$ whenever $A$ is an abelian subvariety of $B$ (Gaudron and Rémond 2014, §8, p. 2091).
- Prove that for every simple complex abelian variety $A$, $\operatorname{rk}_{\operatorname{End}_{\mathbb{C}}(A)} \Omega_A = 2\dim A / \operatorname{rk}_{\mathbb{Z}}(\operatorname{End}_{\mathbb{C}}(A))$ (Gaudron and Rémond 2014, §8, proof of Lemme 8.1, pp. 2091–2092).

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108, <https://doi.org/10.1215/00127094-2782528>: §8, pp. 2091–2092: the invariant $\nu$, p. 2091; Lemme 8.1, pp. 2091–2092.
