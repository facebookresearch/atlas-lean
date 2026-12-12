# Lovász extension of a set function

The Lovász extension interpolates any set function $f$ with $f(\emptyset) = 0$ continuously onto the unit cube $[0, 1]^E$ as a piecewise-linear positively homogeneous functional via the Choquet integral over upper level sets.

Let $E$ be a finite set of size $n \ge 0$ and let $f : 2^E \to \mathbb{R}$ be any set function with $f(\emptyset) = 0$. The **Lovász extension** $\hat{f} : [0, 1]^E \to \mathbb{R}$ (which extends positively homogeneously to all of $\mathbb{R}_{\ge 0}^E$) is defined for $x \in [0, 1]^E$ by the Choquet integral

$$
\hat{f}(x) = \int_0^1 f\bigl(\{ e \in E : x_e \ge \lambda \}\bigr)\, d\lambda.
$$

Equivalently, choosing any bijection $\pi : \{1, \dots, n\} \to E$ ordering $1 \ge x_{\pi(1)} \ge \cdots \ge x_{\pi(n)} \ge 0$ (setting $x_{\pi(n+1)} = 0$) and letting $S_i = \{\pi(1), \dots, \pi(i)\}$ ($S_0 = \emptyset$),

$$
\hat{f}(x) = \sum_{i=1}^n \bigl(x_{\pi(i)} - x_{\pi(i+1)}\bigr) f(S_i) = \sum_{i=1}^n x_{\pi(i)} \bigl(f(S_i) - f(S_{i-1})\bigr).
$$

This expression is independent of how ties among equal coordinates of $x$ are broken, agrees with $f$ on the vertices of the hypercube ($\hat{f}(\chi^S) = f(S)$ for all $S \subseteq E$), is continuous and piecewise linear on the $n!$ simplices of the Kuhn triangulation of $[0, 1]^E$, and equals the expectation $\mathbb{E}[f(\{e : x_e \ge \lambda\})]$ for $\lambda \sim \mathrm{Unif}[0, 1]$.

## Depends on

- [Submodular set function](../../../ComputerScience/approximation-algorithms/maximum-n-times-coverage/is-submodular.md)

## Proof depends on

None.

## Sources

- F. Bach, *Learning with Submodular Functions: A Convex Optimization Perspective*, arXiv:1111.6453, <https://arxiv.org/abs/1111.6453>, read in arXiv's HTML rendering: Chapter 3, Definition 3.1 (Lovász extension), Proposition 3.1 (b), (e), (f) and (i), and §3.1, "Linear interpolation on simplices".
- L. Lovász, "Submodular functions and convexity", in *Mathematical Programming: The State of the Art* (A. Bachem, M. Grötschel, and B. Korte, eds.), Springer, 1983, 235–257, <https://doi.org/10.1007/978-3-642-68874-4_10>, as cited in Bach (reference [135]) for the Lovász extension; not read here.
- S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete Mathematics 58, Elsevier, 2005, <https://www.sciencedirect.com/bookseries/annals-of-discrete-mathematics/vol/58>, as cited in Bach (reference [72]) as a reference work on submodular functions; not read here.
