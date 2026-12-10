# Bolibrukh's theorem on systems with simple poles

Let $\Sigma$ be a finite subset of $\mathbb{C}$. A *system with simple poles* on $\Sigma$ is a linear differential system

$$y'(z) = A(z)\, y(z), \qquad A(z) = \sum_{a \in \Sigma} \frac{A_a}{z - a}, \qquad \sum_{a \in \Sigma} A_a = 0,$$

with complex $n \times n$ matrices $A_a$; the last condition says that the system has no singularity at $\infty$. Its multivalued solutions on $\mathbb{P}^1 \setminus \Sigma$ form a vector space of dimension $n$ on which $\pi_1(\mathbb{P}^1 \setminus \Sigma)$ acts; this is the *monodromy representation* of the system. For a representation $\rho$ of $\pi_1(\mathbb{P}^1 \setminus \Sigma)$ and $a \in \Sigma$ let $M_a$ be the matrix of $\rho$ on a loop that turns once around $a$.

**Theorem.** Let $\rho \colon \pi_1(\mathbb{P}^1 \setminus \Sigma) \to \mathrm{GL}_n(\mathbb{C})$ be a representation such that

1. $\rho$ is not irreducible;
2. each matrix $M_a$ has a single eigenvalue $\mu_a$ and a single Jordan block;
3. $\prod_{a \in \Sigma} \mu_a \ne 1$.

Then $\rho$ is not isomorphic to the monodromy representation of any system with simple poles on $\Sigma$.

The three conditions force $n \ge 4$. An example with $n = 4$ and $\Sigma = \{\alpha, \beta, \gamma\}$ is given by the matrices

$$M_\alpha = \begin{pmatrix} 1 & 1 & 0 & 0 \\ 0 & 1 & 1 & 0 \\ 0 & 0 & 1 & 1 \\ 0 & 0 & 0 & 1 \end{pmatrix}, \quad M_\beta = \begin{pmatrix} 3 & 1 & 1 & -1 \\ -4 & -1 & 1 & 2 \\ 0 & 0 & 3 & 1 \\ 0 & 0 & -4 & -1 \end{pmatrix}, \quad M_\gamma = \begin{pmatrix} -1 & 0 & 2 & -1 \\ 4 & -1 & 0 & 1 \\ 0 & 0 & -1 & 0 \\ 0 & 0 & 4 & -1 \end{pmatrix},$$

which satisfy $M_\alpha M_\beta M_\gamma = 1$ and have eigenvalues $\mu_\alpha = \mu_\beta = 1$ and $\mu_\gamma = -1$.

So the question whether every representation is the monodromy of a system with simple poles at the given points and no other singular point, often called the Riemann–Hilbert problem, has a negative answer.

## Expansion

This page is still to be broken down. A good expansion has definition pages for systems with simple poles on the Riemann sphere and their monodromy representations, for regular singular points and for the orders of a system at a singular point, a page for the inequality on the sum of these orders that the proof uses, and separate pages for the theorem and for the example.

## Sources

- A. Beauville, *Monodromie des systèmes différentiels linéaires à pôles simples sur la sphère de Riemann [d'après A. Bolibruch]*, Séminaire Bourbaki 1992–1993, exposé 765, Astérisque 216 (1993), 103–119: the definitions are in Section 1, p. 103, the theorem and its proof in Section 4, pp. 112–113, and the example on pp. 113–114 (read in the journal's scan).
- A. A. Bolibrukh, *The Riemann–Hilbert problem*, Russian Math. Surveys 45:2 (1990), 1–58.
- A. A. Bolibruch, *Fuchsian systems with reducible monodromy and the Riemann–Hilbert problem*, in *Global Analysis - Studies and Applications V*, Lecture Notes in Mathematics 1520, Springer, 1992, pp. 139–155; Beauville's exposé presents the example of this paper.
- D. V. Anosov and A. A. Bolibruch, *The Riemann–Hilbert Problem*, Aspects of Mathematics 22, Vieweg, 1994.
