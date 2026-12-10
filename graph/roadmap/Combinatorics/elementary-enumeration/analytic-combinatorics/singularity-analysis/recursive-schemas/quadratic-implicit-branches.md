# Branches of an implicit equation at a quadratic point

Let $F(z,w)$ be analytic at $(z_0,w_0)\in\mathbb C^2$ with $z_0\ne0$, and assume $F(z_0,w_0)=0$, $F_z(z_0,w_0)\ne0$, $F_w(z_0,w_0)=0$ and $F_{ww}(z_0,w_0)\ne0$. Fix any ray issuing from $z_0$. There is a neighbourhood $\Omega$ of $z_0$ such that, on the set of $z\in\Omega$ with $z\ne z_0$ and $z$ off the ray, the equation $F(z,w)=0$ has two analytic solutions $w=y_1(z)$ and $w=y_2(z)$ with

$$y_{1,2}(z)=w_0\mp\gamma\sqrt{1-z/z_0}+O(1-z/z_0)\qquad(z\to z_0),\qquad \gamma^2=\frac{2z_0F_z(z_0,w_0)}{F_{ww}(z_0,w_0)},$$

for a branch of the square root analytic off the ray and a fixed choice of $\gamma$.

## Depends on

- [Holomorphic Germs At](../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/holomorphic-germs-at.md)

## Proof depends on

- [Weierstrass preparation theorem](../../../../../Analysis/complex-analysis/several-complex-variables/weierstrass-preparation.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VII.4.1, Lemma VII.3 and its proof by Weierstrass preparation, pp. 469–470](https://ac.cs.princeton.edu/home/AC.pdf).

The printed hypotheses do not exclude $z_0=0$; the printed expansion in $1-z/z_0$ requires $z_0\ne0$, the only case stated here.

- Flajolet and Sedgewick, [authors' errata for the first edition](https://ac.cs.princeton.edu/errata/), the three entries for p. 469 (centre written $(z_0,w_0)$ in the proof, the square-root scale $\sqrt{1-z/r}$, and $w_0$ in place of $y_0$).
