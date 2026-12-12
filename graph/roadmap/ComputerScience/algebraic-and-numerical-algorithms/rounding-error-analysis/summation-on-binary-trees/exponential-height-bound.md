# Exponential height bound in terms of the inputs

Let $x_1,\ldots,x_n$ be $n\ge1$ exactly stored floating-point inputs. Let $\widehat s$ be their sum computed on a binary tree of height $h$, using the same unit roundoff $0<u<1$ throughout and incurring neither underflow nor overflow. Thus each leaf returns its input and each addition of the computed child values $a,b$ returns $(a+b)(1+\delta)$ with $|\delta|\le u$. Then

$$
\left|\widehat s-\sum_{j=1}^n x_j\right|
\le \bigl((1+u)^h-1\bigr)\sum_{j=1}^n |x_j|.
$$

The factor uses the longest path to a leaf, not the total number of additions. For a single leaf, $h=0$ and the error is zero.

## Depends on

- [Binary summation tree](summation-tree.md)
- [Relative-error model for a rounded addition](addition-model.md)

## Proof depends on

- [Leaf weights in the proof of the exponential bound](leaf-weight-proof.md)

## Sources

- M. Lange and S. M. Rump, [*Sharp estimates for perturbation errors in summations*](https://doi.org/10.1090/mcom/3355), *Mathematics of Computation* **88** (2019), 349–368, §1: the first standard model in (1), the classical coefficient in (3) for recursive summation, and the paragraph beginning “For binary summation in a tree of height $h$” for the classical tree-height coefficient. [Authors' manuscript](https://www.tuhh.de/ti3/paper/rump/LaRu2017a.pdf).
