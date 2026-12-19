# Hilbert's twenty-first problem: linear differential equations with prescribed monodromy

For every finite set $\Sigma$ of points of the Riemann sphere and every representation $\rho$ of the fundamental group of $\mathbb{P}^1 \setminus \Sigma$ in $\mathrm{GL}_n(\mathbb{C})$ there is a linear differential equation of order $n$ with rational coefficients, all of whose singular points are regular, whose monodromy is $\rho$. Besides the points of $\Sigma$ the equation may have apparent singular points, at which the monodromy is trivial.

Hilbert asked for a proof "that there always exists a linear differential equation of the Fuchsian class, with given singular points and monodromic group" (Problem 21, pp. 470–471). He describes what is wanted as $n$ functions that are regular away from the given points, grow at most like a power there, and undergo the prescribed linear substitutions when $z$ goes around these points. The statement above is one standard modern reading, for a single equation of order $n$, in which apparent singular points are allowed; in it the answer is positive. For systems of $n$ equations of the first order with regular singular points the answer is positive too. For systems with simple poles at the given points and no other singular point, the reading usually called the Riemann–Hilbert problem, the answer is negative in general and positive for irreducible representations.

## Idea

A linear differential equation with rational coefficients has solutions near every point that is not a pole of the coefficients, and these solutions continue analytically along every path that avoids the poles. Going once around a pole brings a basis of solutions back as another basis, so each loop gives an invertible matrix. This is the monodromy of the equation, and it records how the solutions branch. Riemann studied the hypergeometric equation in this way: it has three singular points, and its solutions are determined by how they branch there. The problem asks for the converse in general: start from the branching and find an equation.

The first step is a system $y' = A(z) y$ whose solutions grow at most like a power of the distance to each singular point. Such a system always exists, by the work of Plemelj. Passing from the system to one equation of order $n$ costs extra singular points at which nothing branches. Asking for more, namely that $A$ has only simple poles, is a different matter. Plemelj's argument for this needs one of the monodromy matrices to be diagonalizable. The problem was long considered solved. The gap was noticed in the early 1980s, and some years later Bolibrukh found representations in dimension $3$ and then $4$ that come from no system with simple poles.

## Statements

- [Fuchsian equations with prescribed monodromy](fuchsian-equations-with-prescribed-monodromy.md)
- [Bolibrukh's theorem on systems with simple poles](bolibrukh-theorem.md): representations that are the monodromy of no system with simple poles at the given points
- [Bolibrukh–Kostov theorem](bolibrukh-kostov-theorem.md): every irreducible representation is the monodromy of a system with simple poles

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 21, pp. 470–471. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- A. Beauville, *Monodromie des systèmes différentiels linéaires à pôles simples sur la sphère de Riemann [d'après A. Bolibruch]*, Séminaire Bourbaki 1992–1993, exposé 765, Astérisque 216 (1993), 103–119; Section 2 for the history and Section 6 for the readings of the problem.
- J. Plemelj, *Riemannsche Funktionenscharen mit gegebener Monodromiegruppe*, Monatsh. Math. Phys. 19 (1908), 211–245.
- A. A. Bolibrukh, *The Riemann–Hilbert problem*, Russian Math. Surveys 45:2 (1990), 1–58, for the first representations that come from no system with simple poles, in dimension $3$, and A. A. Bolibruch, *Fuchsian systems with reducible monodromy and the Riemann–Hilbert problem*, in *Global Analysis - Studies and Applications V*, Lecture Notes in Mathematics 1520, Springer, 1992, pp. 139–155, for those in dimension $4$; both as Beauville's exposé cites them.
- A. A. Bolibrukh, *On sufficient conditions for the positive solvability of the Riemann–Hilbert problem*, Math. Notes 51 (1992), 110–117, and V. P. Kostov, *Fuchsian linear systems on $\mathbb{CP}^1$ and the Riemann–Hilbert problem*, C. R. Acad. Sci. Paris Sér. I Math. 315 (1992), 143–148, for irreducible representations.
- D. V. Anosov and A. A. Bolibruch, *The Riemann–Hilbert Problem*, Aspects of Mathematics 22, Vieweg, 1994.
- N. M. Katz, *An overview of Deligne's work on Hilbert's twenty-first problem*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 537–557.
