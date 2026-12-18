# Differential equation of the Weierstrass function

Let $L$ be a complex period pair with lattice $\Lambda$. Write $G_k=\sum_{\lambda\in\Lambda\setminus\{0\}}\lambda^{-k}$ for $k=4,6$, $g_2=60G_4$ and $g_3=140G_6$. For $z\in\mathbb C\setminus\Lambda$, the Weierstrass function and its derivative $\wp'_L(z)=-\sum_{\lambda\in\Lambda}2/(z-\lambda)^3$ satisfy

$$
\wp'_L(z)^2=4\wp_L(z)^3-g_2\wp_L(z)-g_3.
$$

## Sources

- Mathlib, [`PeriodPair.derivWeierstrassP_sq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean#L1073-L1075), `Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass`.
- J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf#page=94), 2nd ed., World Scientific, 2021, author’s version, Chapter III, Proposition 2.6, pp. 89–90; Milne writes $g_4,g_6$ for $g_2,g_3$.
- A. V. Sutherland, [*18.783 Elliptic Curves*, Lecture 14](https://math.mit.edu/classes/18.783/2025/LectureNotes14.pdf#page=12), MIT, Fall 2025, Theorem 14.29, p. 12.
