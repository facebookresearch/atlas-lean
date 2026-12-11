# Exponential generating function of a labelled class

For a labelled class $X$, put $c_n=|X_n|$. The exponential generating function $F_X$ is the series in $\mathbb Q[[t]]$ whose coefficient of $t^n$ is $c_n/n!$:

$$F_X(t)=\sum_{n\ge 0}\frac{c_n}{n!}t^n.$$

Thus the size-$n$ count, read in $\mathbb Q$, is $n![t^n]F_X(t)$. The constant coefficient is $c_0$.

## Depends on

- [Labelled combinatorial class](labelled-class.md)
- [Counting sequence of a combinatorial class](../ordinary-symbolic-method/counting-sequence.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), 1st ed., Cambridge University Press, 2009: Definition II.2 and Eq. (1), pp. 97–98 (definition, class counts and coefficient recovery); Appendix A.5, pp. 730–731 (formal series over $\mathbb Q$).
