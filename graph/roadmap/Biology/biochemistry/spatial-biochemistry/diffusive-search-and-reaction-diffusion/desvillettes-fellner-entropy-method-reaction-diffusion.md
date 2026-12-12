# Desvillettes-Fellner theorem: entropy-entropy dissipation inequality gives explicit exponential convergence for reversible reaction-diffusion

For a reversible reaction with diffusion in a bounded domain, the relative entropy to equilibrium decays exponentially with an explicit rate, by an entropy-entropy dissipation inequality, giving exponential convergence of concentrations.

Let $\Omega\subset\mathbb R^d$ be bounded with smooth boundary and $|\Omega|=1$, and let $a,b\ge0$ solve $a_t-d_a\Delta a=-\alpha(a^\alpha-b^\beta)$, $b_t-d_b\Delta b=\beta(a^\alpha-b^\beta)$ with homogeneous Neumann conditions, $d_a,d_b>0$, integer stoichiometric coefficients $\alpha,\beta\ge1$ and nonnegative initial data with finite entropy and positive conserved mass $M=\beta\int a+\alpha\int b>0$; solutions are the global solutions with finite entropy considered in the source. The mass determines a unique positive constant equilibrium $(a_\infty,b_\infty)$. With the convention $0\log0=0$, let $E(a,b)=\int(a\log(a/a_\infty)-a+a_\infty)+(b\log(b/b_\infty)-b+b_\infty)$.

**Theorem (Desvillettes and Fellner, 2006).** Under the hypotheses above, there is an explicit $\lambda>0$, depending on $\Omega$, $d_a,d_b$, $\alpha,\beta$ and $M$, such that for the solutions considered in the source:

$$
E(a(t),b(t))\le E(a_0,b_0)\,e^{-\lambda t},\qquad \|a(t)-a_\infty\|_{L^{1}}+\|b(t)-b_\infty\|_{L^{1}}\le C\,e^{-\lambda t/2}.
$$

The proof establishes $D\ge\lambda E$ for the entropy dissipation $D=-\frac{d}{dt}E$ using Poincare-type inequalities and convexity, without linearization, and the $L^1$ bound follows from the Csiszar-Kullback-Pinsker inequality.

## Depends on

None.

## Proof depends on

- [Csiszár–Kullback–Pinsker inequality for strictly positive distributions](../../../../InformationTheory/information-inequalities/csiszar-kullback-pinsker.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Reversible reaction-diffusion system, conserved mass and the unique equilibrium.
2. Relative entropy functional and its dissipation.
3. Entropy-entropy dissipation inequality via Poincare and logarithmic Sobolev-type estimates.
4. Exponential decay of entropy and $L^1$ convergence by Csiszar-Kullback-Pinsker.

## Sources

- [L. Desvillettes and K. Fellner, *Exponential decay toward equilibrium via entropy methods for reaction-diffusion equations*, Journal of Mathematical Analysis and Applications 319(1) (2006), 157-176.](https://doi.org/10.1016/j.jmaa.2005.07.003)
