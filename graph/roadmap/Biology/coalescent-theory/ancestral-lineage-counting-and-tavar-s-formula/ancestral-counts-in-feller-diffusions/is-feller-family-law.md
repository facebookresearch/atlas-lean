# Two-time family law of a Feller diffusion

The two-time family-law predicate for a Feller diffusion of real drift $\alpha$
started at mass $x_0$. With a probability measure `P`, $x_0\ge0$, $r\ge0$ and $s>0$,
`X : Ω → ℝ≥0` is the mass at time $r$ and `F : Ω → FiniteMeasure ℝ` records the
mass at time $r+s$ descended from ancestral labels at time $r$.

The predicate requires measurability of `X` and `F`. For each nonnegative Laplace
variable $q$, it specifies
$\mathbb E_P[e^{-qX}]=e^{-x_0 u_r(q)}$.
For each bounded nonnegative measurable function $f$ on the labels and each measurable
set $B$ of masses, it equates the integrals over $\{X\in B\}$ of
$e^{-\int f\,dF}$ and $e^{-\int_{(0,X]}u_s(f(a))\,da}$.
This is the conditional branching Laplace functional with Lebesgue labels in $(0,X]$;
its atoms are surviving ancestral families. Here
$u_v(q)$ is `fellerLaplaceExponent α v q`, with generator
$\mathcal L f(x)=x f''(x)/2+\alpha x f'(x)$.
The predicate itself accepts an arbitrary measure `P` and real $x_0,r,s$;
the probability and parameter assumptions above are needed for this interpretation.
