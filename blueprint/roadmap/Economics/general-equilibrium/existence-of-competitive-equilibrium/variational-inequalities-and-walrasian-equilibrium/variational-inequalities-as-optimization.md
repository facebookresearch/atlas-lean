# Variational inequalities as optimization

Let $f$ be a proper lower semicontinuous convex function on $\mathbb{R}^n$ with Fenchel conjugate $f^*$, and $F$ a map from $\operatorname{dom} f$ into $\mathbb{R}^n$. For $v \in \operatorname{dom} f$ put

$$\varphi(v) = f(v) + f^*\big(-F(v)\big) + v \cdot F(v),$$

a value in $(-\infty, \infty]$.

**Theorem.** $\varphi(v) \ge 0$ for every $v \in \operatorname{dom} f$, and a point $\bar v \in \operatorname{dom} f$ solves the variational inequality of functional type, $-F(\bar v) \in \partial f(\bar v)$ if and only if $\varphi(\bar v) = 0$. Hence the variational inequality has a solution exactly when $\min_{v \in \operatorname{dom} f} \varphi(v)$ is attained with value $0$, and its solutions are then the minimizers of $\varphi$ over $\operatorname{dom} f$.

**Proof.** Apply the [Fenchel–Young inequality](fenchel-young-inequality-and-its-equality-case.md) at $v$ with $w = -F(v)$: it gives $f(v) + f^*(-F(v)) + v \cdot F(v) \ge 0$, with equality if and only if $-F(v) \in \partial f(v)$. ∎

## Depends on

- [Fenchel–Young inequality and its equality case](fenchel-young-inequality-and-its-equality-case.md)

## Proof depends on

None.

## Sources

- A. Jofré, R. T. Rockafellar and R. J-B. Wets, "Variational inequalities and economic equilibrium", *Mathematics of Operations Research* 32(1):32–50, 2007, <https://doi.org/10.1287/moor.1060.0233>: Section 3, Proposition 2, (3.12) and (3.13), with its proof from (3.11). Locators are to the published article, read from the copy on the second author's university page, page 39.
