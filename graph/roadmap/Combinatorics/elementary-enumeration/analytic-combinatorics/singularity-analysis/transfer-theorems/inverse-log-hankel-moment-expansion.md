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

Follow the contour proof of Theorem 3A of Flajolet and Odlyzko before evaluating the Hankel moments. The [uniform binomial remainder](hankel-log-binomial-remainder.md) supplies the pointwise Taylor estimate on the central contour. The other steps are:

- Deform the Cauchy coefficient contour in the slit plane $\mathbb C\setminus[1,\infty)$, where $M_{a,b}$ is holomorphic. Use the arc $|w|=(4+n^{-2})^{1/2}$ with $\operatorname{Re}w\le 2$, joined to the two sides of the slit from $2\pm i/n$ to $1\pm i/n$ and the left semicircle of radius $1/n$ about $1$. Bound the outer arc contribution by $O(2^{-n})$.
- Under $w=1+t/n$, identify the rescaled path as the horizontal segments from $0\pm i$ to $n\pm i$ joined by the left unit semicircle. Justify the exact identity $n^{-a}M_{a,b}(1+t/n)=\exp(-a\operatorname{Log}(-t))(\log n-\operatorname{Log}(-t))^b(1+t/n)^{-b}$ with principal powers.
- On the rescaled tail $|t|\ge (\log n)^2$, bound the kernel by $O(\exp(-c(\log n)^2))$ for some $c>0$ and show that this decay dominates the remaining powers of $n$ and of $|\log n-\operatorname{Log}(-t)|$, whether $\operatorname{Re}b$ is negative or nonnegative.
- On $|t|<(\log n)^2$, bound the change in the rescaled integral from replacing $(1+t/n)^{-n-1-b}$ by $e^{-t}$ by $O((\log n)^{\operatorname{Re}b}/n)$. After factoring out $(\log n)^b$, integrate the pointwise binomial remainder against $|e^{-t}\exp(-a\operatorname{Log}(-t))|$ to obtain $O((\log n)^{-J-1})$.
- Extend each central moment integral to the full contour $\mathcal H$ and bound the added ray integrals by an amount exponentially small in $(\log n)^2$.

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
- [Uniform binomial remainder for the scaled Hankel logarithm](hankel-log-binomial-remainder.md)

## Sources

- Philippe Flajolet and Andrew Odlyzko, [*Singularity Analysis of Generating Functions*](https://doi.org/10.1137/0403019), SIAM J. Discrete Math. 3 (1990), 216–240, Theorem 3A and its proof, Eqs. (3.12)–(3.17), pp. 227–229, with their $\alpha=-a$ and $\gamma=b$, their contour of Fig. 2(a) and their moments $G_k$ equal to $I_k(a)$; and the closing sentence of the remarks on particular cases after Corollary 6, pp. 231–232, that the results of Theorem 3A remain valid when $\alpha$ or $\gamma$ is a positive integer, with $1/\Gamma(-\alpha)$ read as $0$ for a nonnegative integer $\alpha$.
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, Theorem VI.2 and its proof, p. 385](https://ac.cs.princeton.edu/home/AC.pdf): the expansion of the rescaled integrand and its term-by-term integration into Hankel integrals; [the special cases, pp. 386–387](https://ac.cs.princeton.edu/home/AC.pdf).
