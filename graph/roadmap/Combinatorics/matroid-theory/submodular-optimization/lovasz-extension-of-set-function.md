# Lovász extension of a set function

Let $E$ be a finite set and let $f : 2^E \to \mathbb{R}$ be any set function with $f(\emptyset) = 0$. The **Lovász extension** $\hat{f} : [0, 1]^E \to \mathbb{R}$ is defined for $x \in [0, 1]^E$ by

$$
\hat{f}(x) = \int_0^1 f\bigl(\{ e \in E : x_e \ge \lambda \}\bigr)\, d\lambda.
$$

The integral is with respect to Lebesgue measure, and the upper level sets include equality. One common threshold is used for every coordinate. The normalization $f(\emptyset)=0$ belongs to the definition being stated; forming the displayed finite-interval integral does not use it. Submodularity is not assumed.

## Sources

- F. Bach, *Learning with Submodular Functions: A Convex Optimization Perspective*, [arXiv:1111.6453v2](https://arxiv.org/pdf/1111.6453v2#page=18), printed pp. 16 and 19 (PDF pp. 18 and 21); also read in arXiv's HTML rendering: Chapter 3, Definition 3.1 (Lovász extension), Proposition 3.1 (b), (e), (f) and (i), and §3.1, "Linear interpolation on simplices".
- L. Lovász, "Submodular functions and convexity", in *Mathematical Programming: The State of the Art* (A. Bachem, M. Grötschel, and B. Korte, eds.), Springer, 1983, 235–257, <https://doi.org/10.1007/978-3-642-68874-4_10>, as cited in Bach (reference [135]) for the Lovász extension; not read here.
- S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete Mathematics 58, Elsevier, 2005, <https://www.sciencedirect.com/bookseries/annals-of-discrete-mathematics/vol/58>, as cited in Bach (reference [72]) as a reference work on submodular functions; not read here.
