# Lovász extension of a set function

Let $E$ be a finite set and let $f : 2^E \to \mathbb{R}$ be any set function with $f(\emptyset) = 0$. The **Lovász extension** $\hat{f} : [0, 1]^E \to \mathbb{R}$ is defined for $x \in [0, 1]^E$ by

$$
\hat{f}(x) = \int_0^1 f\bigl(\{ e \in E : x_e \ge \lambda \}\bigr)\, d\lambda.
$$

The integral is with respect to Lebesgue measure, and the upper level sets include equality.

## Sources

- L. Lovász, "Submodular functions and convexity", in *Mathematical Programming: The State of the Art* (A. Bachem, M. Grötschel, and B. Korte, eds.), Springer, 1983, 235–257, §3, <https://doi.org/10.1007/978-3-642-68874-4_10>
- S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete Mathematics 58, Elsevier, 2005, §6.3, pp. 176–180, <https://www.sciencedirect.com/bookseries/annals-of-discrete-mathematics/vol/58>
