# Global attractivity threshold for the delayed Nicholson's blowflies equation

Open problem (Smith's conjecture, recorded by Berezansky, Braverman and Idels): for Nicholson's blowflies equation, prove that the positive equilibrium attracts all positive solutions throughout the region where every characteristic root of its linearization has negative real part. This is the strict linear-stability case of the conjecture.

Nicholson's blowflies equation in the normalized form of the source's Eq. (4) is

$$\frac{dN}{dt} = P\, N(t - \tau)\, e^{-N(t - \tau)} - \delta N(t), \qquad t \ge t_0,$$

with $P > 0$, $\delta > 0$ and delay $\tau \ge 0$, and with initial condition $N(t) = \varphi(t)$ for $t \in [t_0 - \tau, t_0]$, where $\varphi$ is continuous and nonnegative with $\varphi(t_0) > 0$. If $P > \delta$ the equation has the unique positive equilibrium $N^* = \ln(P/\delta)$. Its linearization at $N^*$ is $\dot u(t) = -\delta u(t) + \delta (1 - N^*)\, u(t - \tau)$, and the linearization is exponentially stable precisely when every root $\lambda$ of

$$\lambda + \delta - \delta(1 - N^*)\, e^{-\lambda \tau} = 0$$

has negative real part. Let $\mathcal S$ be the set of $(P, \delta, \tau)$ with $P > \delta$ for which this strict root condition holds. It implies local asymptotic stability but does not decide nonlinear stability at a purely imaginary root.

The source states Smith's conjecture: the positive equilibrium of Eq. (4) attracts all positive solutions for all values of the parameters for which it is locally asymptotically stable. The strict linear-stability case asks whether, for every $(P, \delta, \tau) \in \mathcal S$ and every admissible initial function, $N(t) \to N^*$ as $t \to \infty$.

## What would settle it

A proof that $N(t) \to N^*$ for every admissible initial function whenever $(P, \delta, \tau) \in \mathcal S$; or parameters in $\mathcal S$ together with an admissible initial function whose solution does not converge to $N^*$, for example a positive nonconstant periodic solution.

## Status

Status (as of 2026-12-12): Open problem as posed by Berezansky, Braverman and Idels (2010, Section 2.1, where it is stated as Smith's conjecture). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Berezansky, Braverman and Idels collect known sufficient conditions for global attractivity of $N^*$ in their Section 2.1 and Table 1. They note that the global exponential stability condition (14) of Győri and Trofimchuk implies that $1 < P/\delta < e^2$ is sufficient, independently of the delay. Their Theorem 2.10 (the source's numbering, attributed there to Liz, Tkachenko and Trofimchuk) gives two sufficient conditions, the first of which, $1 < P/\delta \le e$, is delay-independent and the second delay-dependent; they credit Liz, Tkachenko and Trofimchuk with noting how nearly the local and global stability regions agree. Liz and Röst prove dichotomy results for delay equations with negative Schwarzian derivative and discuss related conjectures. Gurney, Blythe and Nisbet introduced the model for Nicholson's blowfly data.

## Depends on

None.

## Proof depends on

None.

## Expansion

A formal statement defines solutions of the delay equation on the phase space of continuous functions on $[t_0 - \tau, t_0]$ with nonnegative values, the characteristic function of the linearization at $N^*$, and the set `S` of parameters where all characteristic roots have negative real part. The strict linear-stability case is the proposition `∀ p ∈ S, ∀ φ admissible, Tendsto (solution p φ) atTop (𝓝 (Nstar p))`.

## Sources

- L. Berezansky, E. Braverman and L. Idels, *Nicholson's blowflies differential equations revisited: main results and open problems*, Applied Mathematical Modelling 34 (2010), 1405–1417, <https://doi.org/10.1016/j.apm.2009.08.027>; locators (Eq. (4), Section 2.1 with condition (14), Theorem 2.10 and Table 1) read in the authors' accepted manuscript.
- H. L. Smith, *Monotone Dynamical Systems: An Introduction to the Theory of Competitive and Cooperative Systems*, Mathematical Surveys and Monographs 41, American Mathematical Society (1995), credited in the source as the origin of the conjecture. <https://doi.org/10.1090/surv/041>
- E. Liz, V. Tkachenko and S. Trofimchuk, *A global stability criterion for scalar functional differential equations*, SIAM Journal on Mathematical Analysis 35 (2003), 596–622, <https://doi.org/10.1137/s0036141001399222>; abstract read in arXiv:math/0112047v2 <https://arxiv.org/abs/math/0112047v2>.
- E. Liz and G. Röst, *Dichotomy results for delay differential equations with negative Schwarzian derivative*, Nonlinear Analysis: Real World Applications 11 (2010), 1422–1430. <https://doi.org/10.1016/j.nonrwa.2009.02.030>
- W. S. C. Gurney, S. P. Blythe and R. M. Nisbet, *Nicholson's blowflies revisited*, Nature 287 (1980), 17–21. <https://doi.org/10.1038/287017a0>
