# The sequence quasinorm and its power metric below exponent one

For $0<p<1$, let $\ell^p(\mathbb N)$ consist of the complex sequences $x$ for which $S(x)=\sum_n|x_n|^p$ is finite, and put $Q(x)=S(x)^{1/p}$. This is a vector space. The function $Q$ vanishes only at zero and satisfies $Q(cx)=|c|Q(x)$, but it does not satisfy the norm triangle inequality. Its relaxed triangle inequality is

$$Q(x+y)\le 2^{1/p-1}\bigl(Q(x)+Q(y)\bigr).$$

By contrast, $S=Q^p$ satisfies the triangle inequality but is homogeneous of degree $p$, not degree one. Thus $d(x,y)=S(x-y)$ is a metric. It gives the same neighborhoods as those defined by $Q$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): use counting measure: the finite-$p$ expression is the $1/p$ power of a sum over coordinates.
- [Real power of a real number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): only nonnegative bases and positive exponents occur in the two gauges.

## Proof depends on

- [Finite Jensen inequality for concave functions](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md): for nonnegative $u,v$ with $u+v>0$, normalize them by $u+v$. Since $t^p\ge t$ on $[0,1]$, this gives $(u+v)^p\le u^p+v^p$. Applying the scalar triangle inequality coordinate by coordinate and summing gives $S(x+y)\le S(x)+S(y)$; this also proves closure under addition. The reverse comparison $u^p+v^p\le2^{1-p}(u+v)^p$ is the midpoint inequality for the concave function $t^p$ (its second derivative is nonpositive for $t>0$, and it is continuous at zero). Use this with $u=Q(x)$ and $v=Q(y)$ and take the $1/p$ power to obtain the stated bound. For two different unit coordinate vectors the sum has $Q$-value $2^{1/p}>2$, which disproves the ordinary triangle inequality.
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): directly from the sum of nonnegative terms, $S(x)=0$ exactly for $x=0$, and $S(cx)=|c|^pS(x)$; this gives scalar closure and the homogeneity of $Q$. Symmetry follows from $S(-x)=S(x)$ and the triangle inequality for $S$ gives that for $d$. At every center $x$, the inequality $Q(x-y)<r$ for $r>0$ is exactly $d(x,y)<r^p$. All positive metric radii occur in this way.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=32), AMS Graduate Studies in Mathematics 157 (2014), §0.2. The quasinorm estimate, failure of the usual triangle inequality and metric construction are posed as an exercise in Problem 0.17, printed p. 20; the formula being extended is (0.25), p. 15.
