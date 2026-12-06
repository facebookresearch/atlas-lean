# James' reflexivity theorem

Let $\mathbb{K}$ be an $\mathrm{RCLike}$ field (the real/complex scalar structure), and let $E$ be a
Banach space over $\mathbb{K}$. The canonical embedding of $E$ into its bidual $E^{**}$ is
surjective if and only if every continuous linear functional $f \colon E \to \mathbb{K}$ attains
its norm on the closed unit ball, that is, there is $x \in E$ with $\|x\| \le 1$ and
$|f(x)| = \|f\|$.

Proof: The reverse implication uses the general real James convex-block argument, with Goldstine
approximation and weak-star cluster hulls. Restriction of scalars converts norm attainment to
real scalar norm attainment via the real-part isometry on duals. Real bidual surjectivity then
implies scalar bidual surjectivity by applying the real-part correspondence to the dual and
comparing the evaluation maps.

## Sources

- R. C. James, *Reflexivity and the Supremum of Linear Functionals*, Annals of Mathematics 66 (1957), [DOI 10.2307/1970122](https://doi.org/10.2307/1970122), the historical separable case described in Moors's introduction.
- W. B. Moors, *A Gentle Introduction to James’ Weak Compactness Theorem and Beyond*, Methods of Functional Analysis and Topology 25 (2019), no. 1, 35–83; [published source](https://mfat.imath.kiev.ua/article/2019/01/mfat_2019_01_1142.pdf), introduction for the 1957/1963/1964 history and Theorem 3.16 for general real norm attainment. The real/complex comparison is the restriction-of-scalars step of the stated proof.
