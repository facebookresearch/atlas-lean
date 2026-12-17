# No fold on the Hopf branch of Wright's equation up to α = 2.3

The branch of slowly oscillating periodic solutions of Wright's equation that is born in the Hopf bifurcation at $\alpha = \pi/2$ has no fold over the parameter interval $[\pi/2 + 7.3165 \times 10^{-4}, 2.3]$; the proof is a computer-assisted continuation in $\alpha$.

**Theorem (Lessard, Theorem 1.4).** For $\alpha > 0$ consider Wright's equation $y'(t) = -\alpha \, y(t - 1)[1 + y(t)]$, and let $F_0$ be the branch of [slowly oscillating periodic solutions](slowly-oscillating-periodic-solution-of-wright.md) (SOPS) that bifurcates from the zero solution, forward in $\alpha$, at the supercritical Hopf bifurcation at $\alpha = \pi/2$, viewed as a set of pairs $(\alpha, y)$ with SOPS counted up to time translation. Let $\varepsilon := 7.3165 \times 10^{-4}$. Then the part of $F_0$ over the parameter range $\alpha \in [\pi/2 + \varepsilon, 2.3]$ has no fold point: it is a continuous branch parameterized by $\alpha$.

## Depends on

- [Slowly oscillating periodic solution of Wright's equation](slowly-oscillating-periodic-solution-of-wright.md)

## Proof depends on

- [Fourier formulation of periodic solutions of Wright's equation](fourier-formulation-of-wright-periodic-solutions.md)
- [Radii-polynomial continuation of solution curves by uniform contraction](radii-polynomial-continuation-by-uniform-contraction.md)

## Remarks

The source's claims beyond the statement above. Lessard reformulates Jones' conjecture as two claims about $\alpha \in (\pi/2, 5.67]$: $F_0$ has no fold, and there is no connected component (isola) of SOPS apart from $F_0$ (Conjecture 1.3); the theorem settles part of the first claim. The source credits the existence of the Hopf branch to Chow and Mallet-Paret, the absence of secondary bifurcations from it to Regala, and uniqueness for $\alpha > 5.67$ to Xie. The cut-off $2.3$ is computational (Section 6), and continuation in $\alpha$ alone cannot reach $\pi/2$ because the zero solution is not hyperbolic there.

## Expansion

A full expansion follows the proof in Section 5: (1) the zero-finding problem $f(x, \alpha) = 0$ in the weighted space $\Omega^s$, its finite projection, the approximate inverse $A$ of Eq. (12) with its invertibility conditions (14) and (16), and the fixed-point map $T(x, \alpha) = x - A f(x, \alpha)$ (Lemmas 3.1–3.2); (2) the validated-continuation lemma (Lemma 4.2) and the radii polynomials $p_k(r, \Delta_\alpha)$ of Definition 4.3, with the uniform tail bound $\hat Z_M$, giving Lemma 4.4 on each parameter step; (3) the explicit $Y$ and $Z$ bounds of Sections 5.1–5.2 (Lemmas 5.1–5.4); (4) Proposition 4.5, which glues consecutive validated segments into one continuous curve, and Procedure 5.6 run with interval arithmetic over $[\pi/2 + \varepsilon, 2.3]$; and (5) the rescaling $y = \beta z$ near $\alpha = \pi/2$ (Section 5.4): periodic solutions of $z'(t) = -\alpha z(t - 1)[1 + \beta z(t)]$ normalized by $z(0) = 0$ and $z'(0) = -1$, with $\alpha$ and the frequency as unknowns, are continued in $\beta \ge 0$ from the solution $z(t) = -\frac{2}{\pi} \sin(\frac{\pi}{2} t)$ at $\beta = 0$, $\alpha = \pi/2$; this identifies the computed curve with the Hopf branch $F_0$, but excludes folds only in the $(\beta, z)$ variables, not folds in $\alpha$ below $\pi/2 + 7.3165 \times 10^{-4}$.

## Sources

- J.-P. Lessard, *Recent advances about the uniqueness of the slowly oscillating periodic solutions of Wright's equation*, J. Differential Equations 248(5) (2010), 992–1016; locators as in the undated [author copy](https://www.math.mcgill.ca/jplessard/papers/wright.pdf) read: Section 1, Conjecture 1.3 and Theorem 1.4; Sections 3–4, Lemmas 3.1–3.2, Lemma 4.2, Definition 4.3, Lemma 4.4 and Proposition 4.5; Section 5, Lemmas 5.1–5.4, Procedure 5.6 and Section 5.4; Section 6.
- J.-P. Lessard, *Continuation of solutions and studying delay differential equations via rigorous numerics*, in *Rigorous Numerics in Dynamics*, Proc. Sympos. Appl. Math. 74, Amer. Math. Soc., Providence, RI (2018), 81–122, [DOI:10.1090/psapm/074/03](https://doi.org/10.1090/psapm/074/03); locators as in the undated author's lecture-notes version read, *Delay differential equations and continuation*, [author copy](https://www.math.mcgill.ca/jplessard/papers/AMS_notes_lessard.pdf), whose numbering may differ from the published chapter: Section 1, Conjecture 1.3; Section 3.2, Theorem 3.12.
