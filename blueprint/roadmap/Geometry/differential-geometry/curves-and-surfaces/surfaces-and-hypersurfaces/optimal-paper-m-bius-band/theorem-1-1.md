# Schwartz's optimal paper Moebius band theorem

Let $a > 0$. If
$f : \mathbb{R}^2 \to \mathbb{R}^3$ is a Moebius embedding of aspect ratio $a$, then
$a > \sqrt{3}$. That is, a smooth embedded paper Moebius band has aspect ratio greater
than $\sqrt{3}$.

## A strip of fixed length: supremum rather than maximum

Take a rectangle of core length $L$ and transverse width $w$. Identifying its two ends of length $w$ with opposite orientations gives the abstract Möbius band for every $w>0$. The restriction on $w$ comes from asking for a **smooth isometric embedding** in three-space, not from the gluing. Rescale lengths by $1/w$: the strip now has unit width and aspect ratio $a=L/w$. The inequality above says that for $L=1$ one must have $w<1/\sqrt{3}$.

What does the triangle in Paulin’s folding picture represent? Schwartz recalls that smooth embedded bands approach the triangular fold with aspect ratios tending to $\sqrt{3}$ from above. Scaling these examples to core length one gives widths tending to $1/\sqrt{3}$ from below: this is a supremum, not an attained width. The folded map has overlapping layers and sharp creases; it is not itself a smooth embedding.

The limiting shape is forced. For any sequence of smooth embedded unit-width bands with aspect ratios tending to $\sqrt{3}$, place the cut-open domains in the plane and their images in space by rigid motions. Compare each of the three triangles of the limiting domain with its counterpart by matching vertices affinely. With this identification the parametrised maps converge uniformly to the triangular folding map. The comparison between strips of different lengths is not an isometry; there is no claim of convergence of derivatives.

See [Paulin, *Introduction topologique à la géométrie*, E.7, footnote 7 and figure, p. 19](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=19), and [R. E. Schwartz, *The optimal paper Moebius band*, §§1.1–1.3 and 2.4, Theorems 1.1–1.2](https://annals.math.princeton.edu/2025/201-1/p05). The strict inequality, the approximating examples and the limit of every nearly optimal sequence are three different assertions.

## Sources

- R. E. Schwartz, `The optimal paper Moebius band`, Annals of Math, 201 (1) 2025. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge. Problem `annals_optimal_moebius` of the lean-eval benchmark.
