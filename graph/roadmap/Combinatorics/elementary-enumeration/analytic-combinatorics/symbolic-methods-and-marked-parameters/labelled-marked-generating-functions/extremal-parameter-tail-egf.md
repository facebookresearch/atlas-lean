# Exact counts and cumulative values from parameter cutoffs

Let $F(z)$ be the EGF of a labelled class with a nonnegative integer parameter $\chi$. For $h\ge0$ let $F_{\le h}(z)$ count objects with $\chi\le h$, and set $F_{\le -1}=0$. The EGF for $\chi=h$ is $F_{\le h}(z)-F_{\le h-1}(z)$. The EGF of the total parameter value over each size layer is

$$\sum_{h\ge0}\bigl(F(z)-F_{\le h}(z)\bigr).$$

The sum is finite in each size degree. The degree-$n$ coefficient is the total divided by $n!$, also when the layer is empty.

## Depends on

- [Exponential generating function of a labelled class](../labelled-symbolic-method/exponential-generating-function.md)
- [Parameters on a combinatorial class](../marked-generating-functions/combinatorial-parameter.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.8.3, exact-level difference and cumulative tail sum, p. 217](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Eq. (28), size normalisation for labels, p. 174](https://ac.cs.princeton.edu/home/AC.pdf).
