# Averaged online hypothesis

Let $K$ be a nonempty convex set in a real vector space. For $T\ge 1$ rounds of online learning on i.i.d. examples,
the **averaged hypothesis** is the arithmetic mean of the decisions $w_1,\ldots,w_T\in K$:

$$
\bar w_T=\frac{1}{T}\sum_{t=1}^T w_t.
$$

The sum starts with the choice before any example and excludes the update after the last example.

## Depends on

- [Online learning on i.i.d. examples](online-learning-on-independent-examples.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

None.

## Sources

- Shai Shalev-Shwartz, [*Online Learning and Online Convex Optimization*](https://www.cs.huji.ac.il/~shais/papers/OLsurvey.pdf), Foundations and Trends in Machine Learning 4(2) (2011), §5, averaging option in the conversion procedure (p. 187).
- Elad Hazan, [*Introduction to Online Convex Optimization*](https://arxiv.org/pdf/1909.05207v3), 2nd ed., author’s copy (arXiv:1909.05207v3, 2023), §9.2, Algorithm 29, lines 2–8 (p. 158).
