# Interval arithmetic operations

Let $X = [a, b]$ and $Y = [c, d]$ be nonempty, closed and bounded real [intervals](interval.md), given by real endpoints $a \le b$ and $c \le d$; point intervals $[a, a]$ are included. The interval arithmetic operations on $X$ and $Y$ form the record of [certified interval results](../real-arithmetic-result.md): nonempty closed bounded intervals $X + Y$, $X - Y$ and $X \times Y$, and, for $0 \notin Y$ only, an interval $X \div Y$; when $0 \in Y$ there is no quotient. Their underlying sets are the pointwise operations,

$$X \circ Y = \{x \circ y : x \in X,\ y \in Y\} \quad \text{for } \circ \in \{+, -, \times\}, \qquad X \div Y = \{x / y : x \in X,\ y \in Y\} \quad \text{when } 0 \notin Y.$$

In particular, each of these intervals contains $x \circ y$ for every $x \in X$ and $y \in Y$ (with $0 \notin Y$ for the quotient). The endpoints are

$$[a, b] + [c, d] = [a + c,\ b + d], \qquad [a, b] - [c, d] = [a - d,\ b - c],$$

and $[a, b] \times [c, d] = [\min P, \max P]$ for the set $P = \{ac, ad, bc, bd\}$ of endpoint products. When $0 \notin [c, d]$, the quotient $[a, b] \div [c, d]$ is the set of products $x z$ with $x \in [a, b]$ and $z \in [1/d, 1/c]$.

## Sources

- T. Hickey, Q. Ju and M. H. van Emden, ["Interval arithmetic: from principles to implementation"](https://doi.org/10.1145/502102.502106), *Journal of the ACM* 48(5):1038–1068, 2001, Section 2.1, Definition 3 (sum, difference and product of real intervals as sets) and Definition 4 (quotient, which for $0 \notin Y$ is the set above); Section 2, Theorem 2 (for nonempty bounded intervals the sum, difference, product, and quotient by an interval not containing $0$, are nonempty bounded intervals); Section 4, Theorem 5 (the product as $[\min P, \max P]$) and the formulas for interval addition and subtraction of bounded intervals in Section 4.5 (not read; unverified).
