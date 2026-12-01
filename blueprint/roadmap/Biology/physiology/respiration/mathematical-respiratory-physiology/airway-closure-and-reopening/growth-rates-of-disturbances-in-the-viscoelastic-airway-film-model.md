# Growth rates of disturbances in the viscoelastic airway film model

In the lubrication model of a thin viscoelastic (Jeffreys) liquid layer lining a rigid tube, with a passive air core,
Weissenberg number $We > 0$, solvent viscosity fraction $\mu_s \in (0, 1]$ and retardation parameter
$\lambda_2 = We\, \mu_s$, a normal-mode disturbance $R = 1 + \varepsilon\,(A e^{g t + i k z} - 1)$ of the interface with real
wave number $k$ has, after linearization in the film-thickness parameter $\varepsilon \to 0$, a growth rate $g$ satisfying

$$3\lambda_2\, g^2 + \bigl(3 - s\, We\bigr)\, g - s = 0, \qquad s = k^2 (1 - k^2).$$

For this quadratic:

1. If $0 < |k| < 1$ (so $s > 0$), it has exactly one positive root,

    $$g_+(k) = \frac{1}{6\lambda_2}\Bigl(-(3 - s\, We) + \sqrt{(3 - s\, We)^2 + 12 \lambda_2 s}\Bigr),$$

    and one negative root.

2. If $|k| > 1$ (so $s < 0$), both roots have negative real part, so the mode decays. If $|k| = 1$ (so $s = 0$), the roots
    are $0$ and $-1/\lambda_2$: the mode is neutral, neither growing nor decaying at linear order. (For $k = 0$ the
    disturbance is a uniform change of thickness and the same two roots occur.)

3. On $0 < |k| < 1$, $g_+$ is a strictly increasing function of $s$, so it is maximal at $|k| = 1/\sqrt 2$, where
    $s = 1/4$, for every $We$ and $\mu_s$.

For the Maxwell model, $\mu_s = 0$ and hence $\lambda_2 = 0$ (outside the range $\mu_s \in (0, 1]$ above), the relation
becomes $(3 - s\,We)\, g = s$. If $0 < We < 12$, then $3 - s\, We > 0$ for every real $k$ (because $s \le 1/4$), so
$g = s/(3 - We\, s)$ for every $k$; it is positive exactly for $0 < |k| < 1$, and its maximum over $0 < |k| < 1$ is
$1/(12 - We)$, attained at $|k| = 1/\sqrt 2$. If $We \ge 12$, the denominator vanishes at some $k$ with $0 < |k| < 1$ and
the growth rate is unbounded there; no maximum is asserted in that case.

Since $s$ depends on $k$ only through $k^2$, the statements are symmetric in the sign of $k$; the source plots $k \ge 0$.
The quadratic is the source's formal linear stability result for its model; the statements above are exact properties
of that quadratic.

## Depends on

## Proof depends on

## Sources

- D. Halpern, H. Fujioka and J. B. Grotberg, "The effect of viscoelasticity on the stability of a pulmonary airway liquid layer", *Physics of Fluids* 22(1) (2010), 011901, <https://doi.org/10.1063/1.3294573>; PubMed Central author manuscript, read as the PMC article page with MathML read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC2821416/>, Section 2 (governing equations, Oldroyd-B layer in a rigid tube with passive air core), Section 3B (Jeffreys-model lubrication equations (24)–(34) for arbitrary $We$, $\lambda_2 = We\,\mu_s$) and Section 4 (normal mode (35), linearization as $\varepsilon \to 0$, the quadratic (36), the unstable root (37), instability for $0 < k < 1$, maximum at $k = 1/\sqrt 2$ independent of $We$, and the Maxwell case (38) with maximum $1/(12 - We)$). The source states items 1 and 3 and the Maxwell case from the formula and its figures; item 2, and the monotonicity in $s$ behind item 3, follow from the signs of the sum and product of the roots and from implicit differentiation, $(6\lambda_2 g_+ + 3 - s\,We)\, g_+' = We\, g_+ + 1$ with $6\lambda_2 g_+ + 3 - s\,We$ equal to the positive square root. The source writes $\mu_r$ once in Equation (8) and once in the text for the quantity it elsewhere calls $\mu_s$; only $\mu_s$ enters here.
