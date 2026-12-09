# Hypothesis-removal check: nonempty interior of the Archimedean amoeba of $x + y + 1 = 0$

Dropping the ultrametric inequality by replacing $(K, v)$ with $(\mathbb{C}, |\cdot|_\infty)$, the amoeba of $x + y + 1 = 0$ is the closed region cut out by the triangle inequalities $e^u + e^w \ge 1$, $e^u + 1 \ge e^w$, $e^w + 1 \ge e^u$, which has nonempty open interior.

Consider the plane line $f(x, y) = x + y + 1 = 0$ in $(\mathbb{C}^\times)^2$ under the Archimedean absolute value $|\cdot|_\infty$, and write $(u, w) = (\log|x|_\infty, \log|y|_\infty) \in \mathbb{R}^2$.

1. (**Exact triangle-inequality characterization.**) There exist $x, y \in \mathbb{C}^\times$ with $|x|_\infty = e^u$, $|y|_\infty = e^w$, and $x + y + 1 = 0$ if and only if the three positive side lengths $e^u$, $e^w$, and $1$ form a (possibly degenerate) Euclidean triangle:

$$\mathcal{A}(x + y + 1) = \left\{ (u, w) \in \mathbb{R}^2 : e^u + e^w \ge 1,\; e^u + 1 \ge e^w,\; e^w + 1 \ge e^u \right\}.$$

2. (**Nonempty interior; failure of 1D polyhedral collapse.**) Because the three inequalities are strict at $(0, 0)$ ($1 + 1 > 1$, realized by $x = e^{2\pi i/3}, y = e^{-2\pi i/3}$), the open square $(-\log\varphi, \log\varphi)^2$ (where $\varphi = (1 + \sqrt{5})/2$ is the golden ratio) lies strictly inside $\mathcal{A}(x + y + 1)$. Hence $\mathcal{A}(x + y + 1)$ has nonempty 2-dimensional interior (and finite area $\pi^2 / 2$) and fails to collapse to a 1-dimensional balanced polyhedral complex.
3. (**Boundary asymptotics.**) The three tentacles of $\mathcal{A}(x + y + 1)$ narrow exponentially around the rays $\{u = w \ge 0\}$, $\{u = 0 \ge w\}$, and $\{w = 0 \ge u\}$ (the sign-reversed image of $\operatorname{trop}(V(x + y + 1))$ under $(X, Y) = (-u, -w)$).

## Depends on

- [Archimedean amoeba of a Laurent polynomial](archimedean-amoeba-of-a-laurent-polynomial.md)
- [Convexity of amoeba complement components](convexity-of-amoeba-complement-components.md)
- [Worked capstone: tropicalization of the plane line $x + y + 1 = 0$](plane-line-tropicalization-capstone.md)

## Proof depends on

- [Archimedean amoeba of a Laurent polynomial](archimedean-amoeba-of-a-laurent-polynomial.md)
- [Convexity of amoeba complement components](convexity-of-amoeba-complement-components.md)
- [Worked capstone: exact balancing of the tropical plane line](plane-line-exact-balancing-verification.md)

## Sources

- Israel M. Gelfand, Mikhail M. Kapranov, and Andrei V. Zelevinsky, *Discriminants, Resultants, and Multidimensional Determinants*, Birkhäuser, 1994 ([doi:10.1007/978-0-8176-4771-1](https://doi.org/10.1007/978-0-8176-4771-1)), Chapter 6, Section 1, Example 1.2, p. 195.
- Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in Mathematics 161, American Mathematical Society, 2015 ([doi:10.1090/gsm/161](https://doi.org/10.1090/gsm/161)), Section 1.4, Example 1.4.4, p. 19.
- Mikael Passare and Hans Rullgård, *Amoebas, Monge–Ampère measures, and triangulations of the Newton polytope*, Duke Mathematical Journal 121 (2004), no. 3, 481–507 ([doi:10.1215/S0012-7094-04-12134-7](https://doi.org/10.1215/S0012-7094-04-12134-7)), Section 2 (area computation $\pi^2/2$), pp. 484–486.
