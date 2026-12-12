# A linear program with nonnegative variables has an optimal extreme point

Consider the linear program that minimizes $c^\top x$ over $x \in \mathbb{R}^n$ subject to $a_i^\top x \ge b_i$ for $i = 1, \dots, m$ and $x_j \ge 0$ for $j = 1, \dots, n$ (so $m \ge n$ constraints, counting $x_j \ge 0$ among them). A feasible solution $\bar x$ is a *basic feasible solution* if $n$ linearly independent vectors $a_i$ have their constraints met with equality at $\bar x$, and a basic feasible solution is the same as an *extreme point* of the feasible region, a feasible solution that is not a convex combination of two other feasible solutions. If the linear program has an optimal solution, then it has an optimal solution that is a basic feasible solution, that is, an optimal extreme point.

## Sources

- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, [electronic edition](https://www.designofapproxalgs.com/book.pdf): Chapter 11, introduction (pp. 281–282): "There is always an optimal solution to the linear program that is a basic feasible solution, and we call such a solution a basic optimal solution", with basic feasible solutions defined as above and said to be equivalent to extreme points. The book states this without proof and does not spell out the hypothesis that the program has an optimal solution, which the page adds.
