# The Pythagoras number after adjoining one rational variable

Let $k$ be a field of characteristic different from $2$, let $t$ be an indeterminate, and let $k(t)$ be the fraction field of the polynomial ring $k[t]$. For a field $F$, write $p(F)$ for the least positive integer that bounds the number of squares needed to represent every finite sum of squares in $F$, and $s(F)$ for the least positive integer that suffices to represent $-1$ as a sum of squares in $F$. Either invariant is $\infty$ if the corresponding integer does not exist. A field is formally real when its level is infinite and nonreal otherwise.

Then

$$
\begin{aligned}
p(k(t)) &\ge p(k)+1 &&\text{if }k\text{ is formally real},\\
p(k(t)) &= s(k)+1 &&\text{if }k\text{ is nonreal}.
\end{aligned}
$$

Here $\infty+1=\infty$. The formally real case asserts a lower bound, not an equality.

## Depends on

- [Fraction classes of an integral domain form a field](../integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Field](../field.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../domain.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Level of a field or ring](level.md)
- [Pythagoras number of a field or ring](pythagoras-number.md)

## Proof depends on

- [Adding the variable square raises the square count by one in the anisotropic range](variable-square-shift.md)
- [A variable square plus a nonzero constant is not a square](variable-square-plus-constant.md)
- [Level is unchanged in four one-variable constructions](one-variable-level.md)
- [The two possible Pythagoras numbers at finite level](finite-level-bound.md)

## Proof

Suppose first that $k$ is formally real. The sum $t^2+1$ is not a single square in $k(t)$. For each integer $m$ with $2\le m\le p(k)$, choose a sum of squares $a$ in $k$ that is not a sum of $m-1$ squares, even with zeros allowed. Such an $a$ exists by the definition of $p(k)$ and is nonzero. Then $t^2+a$ is a sum of squares in $k(t)$, but the variable-square comparison with $n=m-1$ shows that it is not a sum of $m$ squares. Thus no positive integer up to $p(k)$ is a bound in $k(t)$. If $p(k)=\infty$, this rules out every finite bound.

Now suppose that $k$ is nonreal and put $s=s(k)$. The element $t^2-1$ is a sum of $s+1$ squares in $k(t)$. If $s\ge2$, the comparison with $a=-1$ and $n=s-1$ rules out a representation by $s$ squares, since $-1$ is not a sum of $s-1$ squares in $k$. If $s=1$, the one-square obstruction rules out a representation by a single square. Hence $p(k(t))\ge s+1$. The unchanged-level result gives $s(k(t))=s$, and the finite-level bound gives $p(k(t))\le s+1$.

## Related results

- [When a field admits an order](../sums-of-squares-and-orderable-fields/field-orderability.md)

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258, DOI `10.1016/j.jalgebra.2014.11.026`. In arXiv:1303.1005v2, see (2.1), p. 3, for the definitions; (2.2)(5), p. 4, for the square-representation comparison and the two-case conclusion; and (2.2)(1), p. 4, for the finite-level bound.
