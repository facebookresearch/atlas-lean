# Completeness in the function-and-derivative norm on an interval

On a compact interval $I=[a,b]$ with $a<b$, give the complex vector space $C^1(I)$ the norm

$$N(f)=\max_{x\in I}|f(x)|+\max_{x\in I}|f'(x)|.$$

Then $C^1(I)$ is a Banach space. The derivative extends continuously to the endpoints, where it is the corresponding one-sided derivative. Thus for any $N$-Cauchy sequence of functions, the uniform limit of their derivatives is the derivative of their uniform limit.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the independent variable is real; the complex values have their usual absolute value norm.
- [Normed vector space](normed-space.md): the sum is homogeneous and satisfies the triangle inequality because each maximum does; definiteness follows already from the function term.
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md): for a norm metric, completeness means that every Cauchy sequence converges in that metric.

## Proof depends on

- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the moduli of $f$ and its continuous derivative attain finite maxima on $I$.
- [Completeness of continuous functions in the maximum norm](two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/maximum-norm-completeness.md): if $(f_n)$ is $N$-Cauchy, both $(f_n)$ and $(f_n^\prime)$ are uniformly Cauchy in $C(I)$. Write $f$ and $g$ for the two continuous uniform limits. It remains to check that these limits form a function and its derivative.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for each $x\in I$ use $f_n(x)-f_n(a)=\int_a^x f_n^\prime(s)\,ds$. The error on replacing the integrand by $g$ is at most $(b-a)\max_I|f_n^\prime-g|$, hence $f(x)=f(a)+\int_a^x g(s)\,ds$. For $h\ne0$ with $x+h\in I$, the modulus of $(f(x+h)-f(x))/h-g(x)$ is bounded by the maximum of $|g(s)-g(x)|$ between $x$ and $x+h$. Continuity makes it tend to zero, including with one-sided increments at the endpoints. Therefore $f^\prime=g$, and the two uniform convergences give $N(f_n-f)\to0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=42), AMS Graduate Studies in Mathematics 157 (2014), §0.5. Completeness for the sum of the two maxima is posed as an exercise in Problem 0.29, printed p. 30. See §0.2 for the maximum norm on continuous functions, (0.19), p. 14.
