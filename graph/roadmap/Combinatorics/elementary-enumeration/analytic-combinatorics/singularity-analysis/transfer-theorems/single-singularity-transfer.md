# Transfer of an expansion at one singularity

Let $F$ be a holomorphic germ at $0$ with a singularity at $\xi\ne0$. Suppose it extends holomorphically to $\xi D$ for a Delta domain $D$ at $1$. Let $A$ be a finite complex linear combination of the models $M_{a,b}$, with exponents allowed to vary between summands, and let $M_{u,v}$ be a single model. Use $\mathcal E$ to denote either $O$ or $o$, consistently throughout. If

$$
 F(z)-A(z/\xi)=\mathcal E\bigl(M_{u,v}(z/\xi)\bigr)
 \qquad (z\longrightarrow\xi,\ z\in\xi D),
$$

then, as $n\to\infty$,

$$
 [z^n]F(z)=\xi^{-n}[w^n]A(w)
 +\mathcal E\bigl(|\xi|^{-n}n^{\operatorname{Re}u-1}(\log n)^{\operatorname{Re}v}\bigr).
$$

Bounds for complex-valued functions mean bounds on the modulus. In the error, the real parts give the positive comparison scale; there is no gamma factor. The main term retains the complex factor $\xi^{-n}$ and uses the exact model coefficients before any asymptotic truncation.

## Proof bridge

Write $g(w)=F(\xi w)$. For $r=|1-w|$ near zero, $-\operatorname{Log}(1-w)=\log(1/r)-i\arg(1-w)$, with bounded imaginary part. Since $w\to1$, $H(w)$ has modulus comparable to $\log(1/r)$ and its principal argument stays bounded. Taking absolute values of the complex powers shows that $|M_{u,v}(w)|$ is bounded above and below by fixed positive multiples of $r^{-\operatorname{Re}u}(\log(1/r))^{\operatorname{Re}v}$. Apply real-exponent transfer to $g-A$, then rescale the two Cauchy coefficient integrals by $z=\xi w$, using interior circles of radii $|\xi|r_0$ and $r_0$ respectively. The substitution contributes $\xi^{-n}$, so $[z^n]F(z)=\xi^{-n}[w^n]g(w)$.

## Depends on

- [Delta domains](delta-domain.md)
- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)

## Proof depends on

- [Big-O transfer in a Delta domain](big-o-transfer.md)
- [Little-o transfer in a Delta domain](little-o-transfer.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Change of variables in a complex line integral](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/curve-integral-map-eq-comp-mul-deriv.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.4, Theorem VI.4 and Eqs. (29)–(31), pp. 393–394](https://ac.cs.princeton.edu/home/AC.pdf); [authors’ errata, p. 393, normalising substitution](https://ac.cs.princeton.edu/errata).
