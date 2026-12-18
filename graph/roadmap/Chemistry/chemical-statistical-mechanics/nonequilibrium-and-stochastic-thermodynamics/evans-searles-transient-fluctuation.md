# Evans-Searles Transient Fluctuation Theorem

For time-reversible deterministic dynamics started from a time-reversal-invariant density, the time-integrated dissipation function takes the value $A$ exactly $e^{A}$ times more often than the value $-A$, so its mean is nonnegative.

Let $D\subseteq\mathbb{R}^{n}$ be open, let $V:D\to\mathbb{R}^{n}$ be a $C^{1}$ vector field whose flow $S^{t}:D\to D$ is defined for all $t\in\mathbb{R}$, and let $\Lambda=\nabla\cdot V$ be the phase-space compression rate. Let $M:\mathbb{R}^{n}\to\mathbb{R}^{n}$ be a linear involution with $|\det M|=1$ and $M(D)=D$ such that $M\circ S^{t}\circ M=S^{-t}$ for all $t$ (time reversibility). Let $f_{0}$ be a probability density on $D$ with $f_{0}>0$ on $D$ and $f_{0}\circ M=f_{0}$. For $t>0$ define the dissipation function

$$
\Omega_{t}(\Gamma)=\ln\frac{f_{0}(\Gamma)}{f_{0}(S^{t}\Gamma)}-\int_{0}^{t}\Lambda(S^{s}\Gamma)\,ds ,\qquad \Gamma\in D .
$$

Then for every $t>0$ and every bounded measurable $g:\mathbb{R}\to\mathbb{R}$, with expectations taken over $\Gamma\sim f_{0}$,

$$
\mathbb{E}\big[g(-\Omega_{t})\big]=\mathbb{E}\big[g(\Omega_{t})\,e^{-\Omega_{t}}\big].
$$

Equivalently, the law $P_{t}$ of $\Omega_{t}$ satisfies $dP_{t}(-a)=e^{-a}\,dP_{t}(a)$; whenever $P_{t}$ has a density $p_{t}$, this reads $p_{t}(A)/p_{t}(-A)=e^{A}$ for all $A$ with $p_{t}(-A)>0$. Taking $g\equiv1$ gives $\mathbb{E}[e^{-\Omega_{t}}]=1$, and Jensen's inequality then gives $\mathbb{E}[\Omega_{t}]\ge0$.

## Context

The transient fluctuation theorem quantifies how often finite systems driven by thermostatted reversible dynamics appear to violate the second law, and it underlies the analysis of nonequilibrium molecular-dynamics simulations and single-molecule experiments in chemistry.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof substitutes $\Gamma'=MS^{t}\Gamma$ in the expectation of $g(\Omega_{t})e^{-\Omega_{t}}$. The needed sub-lemmas are: the Liouville formula $\det DS^{t}(\Gamma)=\exp\int_{0}^{t}\Lambda(S^{s}\Gamma)\,ds$; the reversibility identity $\Lambda\circ M=-\Lambda$, which follows from $MV=-V\circ M$ and linearity of $M$; and the antisymmetry $\Omega_{t}(MS^{t}\Gamma)=-\Omega_{t}(\Gamma)$, obtained from $S^{s}MS^{t}=MS^{t-s}$ and $f_{0}\circ M=f_{0}$. Combining the change of variables with the Jacobian cancels the factor $e^{-\Omega_{t}}$ exactly. The mean inequality is Jensen's inequality for the convex function $x\mapsto e^{-x}$, using integrability of $e^{-\Omega_{t}}$ supplied by the identity itself.

## Sources

- [D. J. Evans and D. J. Searles, Equilibrium microstates which generate second law violating steady states, Phys. Rev. E 50 (1994) 1645-1648](https://doi.org/10.1103/PhysRevE.50.1645)
- [D. J. Evans, E. G. D. Cohen and G. P. Morriss, Probability of second law violations in shearing steady states, Phys. Rev. Lett. 71 (1993) 2401-2404](https://doi.org/10.1103/PhysRevLett.71.2401)
