# Inverse-logarithm coefficient expansion with Hankel moments

Fix $a,b\in\mathbb C$. Take the oriented path $\mathcal H$ from $+\infty+i$ along the line $\operatorname{Im}t=1$ to $i$, then around the left half of the unit circle to $-i$, then along $\operatorname{Im}t=-1$ towards $+\infty-i$, and let $\operatorname{Log}(-t)$ be the principal logarithm of $-t$ along it. For each integer $j\ge0$ set

$$
I_j(a)=-\frac{1}{2\pi i}\int_{\mathcal H}e^{-t}\exp\bigl(-a\operatorname{Log}(-t)\bigr)\bigl(\operatorname{Log}(-t)\bigr)^j\,dt,
$$

an integral that converges absolutely along the two horizontal rays. For every integer $J\ge0$, the ordinary coefficients of the normalised model $M_{a,b}$ satisfy

$$
[w^n]M_{a,b}(w)=n^{a-1}(\log n)^b\left(
\sum_{j=0}^J \binom{b}{j}(-1)^jI_j(a)(\log n)^{-j}
+O((\log n)^{-J-1})\right)\qquad(n\longrightarrow\infty).
$$

The binomial factor is the falling product of $j$ factors starting at $b$, divided by $j!$, and is $1$ for $j=0$. The powers of $n$ and of $\log n$ use their positive real bases for $n>1$. The constant in the error term depends on $a$, $b$ and $J$.

## Expansion

Follow the proof of Theorem 3A of Flajolet and Odlyzko, which reaches this form before it evaluates the moments $I_j(a)$. A good expansion gives separate pages for these steps:

- the contour: Cauchy's coefficient formula, deformed in the plane slit along $[1,\infty)$, where $M_{a,b}$ is holomorphic, onto the arc of the circle $|w|=(4+n^{-2})^{1/2}$ with $\operatorname{Re}w\le2$ together with the loop around $[1,2]$ at distance $1/n$; the arc contributes $O(2^{-n})$;
- the rescaled integrand: under $w=1+t/n$ the loop becomes the loop around $[0,n]$ at distance $1$, along which $n^{-a}M_{a,b}(1+t/n)=\exp(-a\operatorname{Log}(-t))\,(\log n-\operatorname{Log}(-t))^b\,(1+t/n)^{-b}$ with principal powers;
- the tail: on the part of that loop with $|t|\ge(\log n)^2$ the integrand carries a factor $O(\exp(-c(\log n)^2))$ for some $c>0$, which outweighs the remaining powers of $n$ and of $|\log n-\operatorname{Log}(-t)|$, for either sign of $\operatorname{Re}b$;
- the central part, $|t|<(\log n)^2$: replacing $(1+t/n)^{-n-1-b}$ by $e^{-t}$ changes the integral by $O((\log n)^{\operatorname{Re}b}/n)$, and expanding $(1-\operatorname{Log}(-t)/\log n)^b$ to order $J$ leaves a remainder of order $|\operatorname{Log}(-t)/\log n|^{J+1}$, uniformly there, which integrates to $O((\log n)^{-J-1})$ against $|e^{-t}\exp(-a\operatorname{Log}(-t))|$;
- the completion: extending the central part of the loop to $\mathcal H$ changes each moment integral by an exponentially small amount.

## Depends on

- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [Change of variables in a complex line integral](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/curve-integral-map-eq-comp-mul-deriv.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)
- [Integrability of $e^{-t} t^n$ on $(0, \infty)$](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-integral/integrable-on-exp-neg-mul-pow.md)

## Sources

- Philippe Flajolet and Andrew Odlyzko, [*Singularity Analysis of Generating Functions*](https://doi.org/10.1137/0403019), SIAM J. Discrete Math. 3 (1990), 216–240, Theorem 3A and its proof, Eqs. (3.12)–(3.17), pp. 227–229, with their $\alpha=-a$ and $\gamma=b$, their contour of Fig. 2(a) and their moments $G_k$ equal to $I_k(a)$; and the closing sentence of the remarks on particular cases after Corollary 6, pp. 231–232, that the results of Theorem 3A remain valid when $\alpha$ or $\gamma$ is a positive integer, with $1/\Gamma(-\alpha)$ read as $0$ for a nonnegative integer $\alpha$.
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, Theorem VI.2 and its proof, p. 385](https://ac.cs.princeton.edu/home/AC.pdf): the expansion of the rescaled integrand and its term-by-term integration into Hankel integrals; [the special cases, pp. 386–387](https://ac.cs.princeton.edu/home/AC.pdf).
