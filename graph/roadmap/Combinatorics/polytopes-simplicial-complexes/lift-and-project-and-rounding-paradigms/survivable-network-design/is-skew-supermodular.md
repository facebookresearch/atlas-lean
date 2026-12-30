# Skew-supermodular requirement function

Let $V$ be a finite set. A function $f : 2^V \to \mathbb{Z}$ is *skew-supermodular*, or *weakly supermodular*, if $f(\emptyset) = f(V) = 0$ and for all $A, B \subseteq V$ at least one of the following two inequalities holds:

$$
f(A) + f(B) \le f(A \cup B) + f(A \cap B), \qquad f(A) + f(B) \le f(A \setminus B) + f(B \setminus A).
$$

Which of the two holds may depend on the pair $A, B$.

## Sources

- K. Jain, "A factor 2 approximation algorithm for the generalized Steiner network problem", *Combinatorica* 21(1) (2001), 39–60, <https://doi.org/10.1007/s004930170004>, §2 (not read; unverified)
- L. C. Lau, R. Ravi, and M. Singh, *Iterative Methods in Combinatorial Optimization*, Cambridge University Press, 2011, <https://doi.org/10.1017/CBO9780511977152>, Definition 2.3.10, which has no condition $f(\emptyset) = f(V) = 0$ (not read; unverified)
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, numbering of the electronic edition on the authors' website, <https://www.designofapproxalgs.com/book.pdf>, §11.3, Definition 11.19 (p. 298) (not read; unverified)
