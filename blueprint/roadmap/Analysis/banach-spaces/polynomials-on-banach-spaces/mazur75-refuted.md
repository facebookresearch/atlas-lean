# Mazur's Scottish Book Problem 75 fails in general Banach spaces

The [Scottish Book Problem 75 claim](scottish-book-problem75-claim.md) is false: there are a real
Banach space $E$, a set $R \subseteq E$, a continuous polynomial $W : E \to \mathbb{R}$ and a real
$\alpha \ne 0$ such that for some $\varepsilon > 0$ the values $|W(x)|$ are bounded on the open
$\varepsilon$-neighbourhood of $R$, that is, for the $x \in E$ with
$\operatorname{dist}(x, r) < \varepsilon$ for some $r \in R$, but for every $\delta > 0$ they are
unbounded on the open $\delta$-neighbourhood of the scaled set $\alpha R = \{\alpha r : r \in R\}$.
As there, a continuous polynomial is a map $W(x) = \sum_{j=0}^{n} P_j(x, \dots, x)$ of some finite
degree $n$, where each $P_j$ is a continuous $j$-linear form on $E$ and the $j = 0$ term is a
constant.

## Proof sketch

Plichko and Zagorodnyuk start from a minimal sequence $(x_m)$ in an infinite-dimensional normed
space $X$, one in which no term lies in the closed linear span of the others; such a sequence
exists in every infinite-dimensional normed space. They take numbers $b_m > 0$ and continuous
linear functionals $f_n$ of norm $1$ with $f_n(b_m x_m) = \delta_{nm}$, put $y_m = b_m x_m$,
$R = \{m^3 y_m : m \ge 1\}$ and
$W(x) = \sum_{n \ge 1} n^{-2} f_n(x) - \sum_{n \ge 1} n^{-5} f_n(x)^2$, a continuous polynomial
of degree two that is not homogeneous. Then $|W|$ is bounded on the open $1$-neighbourhood of
$R$, while $W(\alpha m^3 y_m) = (\alpha - \alpha^2) m$, so $W$ is unbounded on $\alpha R$, hence
on every open $\delta$-neighbourhood of $\alpha R$, whenever $\alpha \ne \alpha^2$, for instance
for $\alpha = \tfrac12$. Taking for $X$ a real Banach space such as $\ell^2$ gives the statement.

No homogeneous quadratic $W(x) = B(x, x)$ can be a counterexample, since $W(\alpha x) = \alpha^2 W(x)$.

## Sources

- S. Mazur, Problem 75 of the Scottish Book; refuted by A. Plichko and A. Zagorodnyuk, "On automatic continuity and three problems of 'The Scottish Book' concerning the boundedness of polynomial functionals", J. Math. Anal. Appl. 220 (1998), 477–494, Section 3, Proposition 6 and its proof, pp. 487–488, <https://doi.org/10.1006/jmaa.1997.5826>: for a minimal sequence $(x_m)$ in a normed space there are numbers $a_m > 0$ and a continuous polynomial of degree two that is bounded on the neighbourhood of radius $1$ of $M = \{a_m x_m\}$ but unbounded on $aM$ whenever $a \ne a^2$. V. Pestov's preprint "Two 1935 questions of Mazur about polynomials in Banach spaces: a counter-example" (1997, arXiv:funct-an/9705002, Sections 2–3), which Plichko and Zagorodnyuk cite (p. 480), reports a counterexample of degree two on $\ell^2$, bounded on an $\varepsilon$-neighbourhood of an unbounded set $R$ but unbounded on $\tfrac12 R$. In the Euclidean case the statement is true, per typescript Ad 75.
