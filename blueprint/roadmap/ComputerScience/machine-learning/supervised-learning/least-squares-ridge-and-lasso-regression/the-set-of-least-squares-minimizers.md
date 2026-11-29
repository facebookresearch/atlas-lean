# The set of least-squares minimizers

Let $X$ be a real matrix with $m$ rows and columns indexed by a finite set $\iota$, let $y \in \mathbb{R}^m$, and let $S(\theta) = \|y - X\theta\|^2$ be the residual sum of squares, with the Euclidean norm. Let $\theta_0$ be any solution of the normal equations $X^\top X\theta_0 = X^\top y$. Then the minimizers form an affine subspace:

$$\{\theta : S(\theta) \le S(\theta') \text{ for all } \theta'\} = \theta_0 + \ker X.$$

The statement allows rank-deficient $X$, including zero columns or rows.

**Proof.** By the normal-equation characterization, $\theta$ is a minimizer if and only if $X^\top X \theta = X^\top y$, that is, $X^\top X(\theta - \theta_0) = 0$. Since $v^\top X^\top X v = \|Xv\|^2$, $\ker X^\top X = \ker X$, which gives the statement.

## Remarks

Such a $\theta_0$ always exists ([Least-squares estimates exist](exists-normal.md)).

Every minimizer gives the same fitted vector $X\theta_0$, the orthogonal projection of $y$ onto the column space of $X$, and the minimizer is unique exactly when $X$ has full column rank ([Least-squares fitted values are the orthogonal projection onto the column space](../../../../Probability/linear-models-multivariate/ordinary-least-squares/fitted-values-are-the-orthogonal-projection.md)).

## Informally uses

- [Least squares and the normal equations](rss-le-iff-normal.md): minimizers are exactly the solutions of the normal equations

## Sources

- S. Boyd and L. Vandenberghe, *Introduction to Applied Linear Algebra: Vectors, Matrices, and Least Squares*, Cambridge University Press, 2018, <https://web.stanford.edu/~boyd/vmls/vmls.pdf>, Section 12.2 (pp. 227–231): under the assumption that the columns of $A$ are linearly independent, the normal equations $A^\top A x = A^\top b$, their unique solution $\hat x = (A^\top A)^{-1}A^\top b$, and the orthogonality principle (12.9). The rank-deficient minimizer set is derived on the page.
