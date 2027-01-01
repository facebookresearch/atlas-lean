# Tate's uniformization of an elliptic curve with multiplicative reduction

Let $K$ be a finite extension of $\mathbb Q_\ell$, with the normalized valuation $v$, an algebraic closure $\overline K$ and the absolute Galois group $G_K$, which acts on the coordinates of points. Let $E$ be an elliptic curve over $K$ with [multiplicative reduction](../../../../NumberTheory/arithmetic-geometry/birch-and-swinnerton-dyer-conjecture/invariants-and-conjecture/reduction-of-a-minimal-weierstrass-equation.md).

**Theorem (Tate).** There are an element $q\in K^\times$ with $v(q)>0$, an unramified character $\psi:G_K\to\{\pm1\}$ and an isomorphism of groups

$$
\varphi:\overline K^\times/q^{\mathbb Z}\longrightarrow E(\overline K)
\qquad\text{with}\qquad
\sigma(\varphi(z))=\varphi\bigl(\sigma(z)^{\psi(\sigma)}\bigr)\quad(\sigma\in G_K).
$$

Moreover:

1. $v(q)$ is the valuation of the discriminant of a [minimal Weierstrass equation](../../../../NumberTheory/arithmetic-geometry/birch-and-swinnerton-dyer-conjecture/invariants-and-conjecture/minimal-weierstrass-equation-over-a-dvr.md) of $E$.
2. $\psi$ is trivial if and only if the reduction is split, that is, if the two tangent directions at the singular point of the reduced curve are defined over the residue field.

Here a character of $G_K$ is unramified if it is trivial on the inertia group.

## Depends on

- [Reduction of a minimal Weierstrass equation](../../../../NumberTheory/arithmetic-geometry/birch-and-swinnerton-dyer-conjecture/invariants-and-conjecture/reduction-of-a-minimal-weierstrass-equation.md)
- [Existence of a minimal Weierstrass equation over a discrete valuation ring](../../../../NumberTheory/arithmetic-geometry/birch-and-swinnerton-dyer-conjecture/invariants-and-conjecture/minimal-weierstrass-equation-over-a-dvr.md)

## Proof depends on

- [The integral Tate model](tate-power-series.md), for the curve that is uniformized when its parameter is specialized to $q$

## Expansion

- Source check: compare the two items with Theorems 3.1 and 5.3 of Chapter V of the book cited below, in particular the twist in the case of nonsplit reduction.
- A good expansion gives pages to the convergence of the coefficients $a_4(q)$ and $a_6(q)$ of the Tate model for $v(q)>0$, to the isomorphism for this curve, and to the choice of $q$ from the $j$-invariant of $E$.

## Sources

- J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in Mathematics 151, Springer, 1994, Chapter V, Theorem 3.1, for the uniformization of the Tate curve, and Theorem 5.3, for elliptic curves with multiplicative reduction.
