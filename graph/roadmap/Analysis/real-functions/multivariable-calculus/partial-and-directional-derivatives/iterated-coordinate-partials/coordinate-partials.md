# Coordinate derivatives in a prescribed order

Given a real-valued function $f$ on
$\mathbb R^n$ and a finite list of indices $i_1,\ldots,i_m$, form
$\partial_{i_1}(\partial_{i_2}(\cdots\partial_{i_m}f))$ by differentiating first in the last
listed direction. Each coordinate derivative is the derivative at zero of the translated
coordinate slice and has value zero where that derivative does not exist. The empty list returns
$f$ itself. Indices may be repeated.

## Sources

- Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.6, Definition 8.6.1 and the preceding description of higher partial derivatives, pp. 59–60. The total list-indexed definition, including its convention for missing derivatives, is used here.
