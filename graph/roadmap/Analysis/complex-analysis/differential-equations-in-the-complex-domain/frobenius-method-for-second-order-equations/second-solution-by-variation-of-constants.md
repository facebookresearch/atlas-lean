# A second solution by variation of constants

Keep the setting of [the first Frobenius solution](first-frobenius-solution.md): $0$ is a regular singular point of $y''+py'+qy=0$, $\alpha_1,\alpha_2$ are the characteristic exponents with $\operatorname{Re}\alpha_1\ge\operatorname{Re}\alpha_2$, and $y_1=z^{\alpha_1}h_1$ with $h_1(0)=1$. Then there are $\delta>0$ and coefficients $c_j$ with $c_0\ne0$, the series $\sum_j c_jz^j$ converging for $|z|<\delta$, such that $y_2=c\,y_1$ is a solution independent of $y_1$ on the slit disc $0<|z|<\delta$, $z\notin(-\infty,0]$, where

$$
c'(z)=z^{\alpha_2-\alpha_1-1}\sum_{j\ge0}c_jz^j
$$

and, up to an additive constant,

- if $\alpha_1-\alpha_2\notin\mathbb Z_{\ge0}$:

    $$
    c(z)=z^{\alpha_2-\alpha_1}\sum_{j\ge0}\frac{c_j}{\alpha_2-\alpha_1+j}\,z^j ;
    $$

- if $\alpha_1-\alpha_2=m\in\mathbb Z_{\ge0}$:

    $$
    c(z)=z^{\alpha_2-\alpha_1}\sum_{j\ge0,\ j\ne m}\frac{c_j}{\alpha_2-\alpha_1+j}\,z^j+c_m\log z ,
    $$

    where $c_m$ may vanish when $m>0$ and $c_m=c_0\ne0$ when $m=0$.

## Depends on

- [The first Frobenius solution at a regular singular point](first-frobenius-solution.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Proof depends on

- [First-order equations with a simple pole](first-order-equation-with-a-simple-pole.md): applied to the first-order equation satisfied by $c'$.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.2, (4.42)–(4.47), p. 119 (the variation-of-constants ansatz, the first-order equation for $c'$, Lemma 4.4, and the integration).
