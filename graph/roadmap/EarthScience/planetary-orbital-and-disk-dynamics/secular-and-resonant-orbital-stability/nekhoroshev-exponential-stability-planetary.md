# Nekhoroshev's exponential stability theorem for near-integrable planetary Hamiltonians

The actions of a steep near-integrable analytic Hamiltonian system stay close to their initial values for times exponentially long in the inverse size of the perturbation.

## Statement

Let $D\subset\mathbb{R}^n$ be open and bounded, and let

$$
H(I,\varphi)=h(I)+\varepsilon f(I,\varphi),\qquad(I,\varphi)\in D\times\mathbb{T}^n,
$$

be real analytic and bounded on a fixed complex neighborhood of $\overline{D}\times\mathbb{T}^n$, with $|f|\le1$ there and $h$ steep on $D$ (for example $h$ with positive definite Hessian $\nabla^2h$ on $D$). Then there are constants $\varepsilon_0,a,b,C,T_0>0$, depending only on $n$, $h$ and the analyticity domain, such that for every $0<\varepsilon<\varepsilon_0$ every solution with $I(0)\in D$ at distance at least $C\varepsilon^b$ from the boundary satisfies

$$
|I(t)-I(0)|\le C\varepsilon^b\qquad\text{for}\qquad|t|\le T_0\exp\left((\varepsilon_0/\varepsilon)^a\right).
$$

The planetary $N$-body Hamiltonian, written in Poincaré variables with $\varepsilon$ the ratio of planetary to stellar mass, has this near-integrable form except that its Keplerian part depends only on the $N$ semi-major-axis actions; extending the theorem to this properly degenerate case guarantees that the semi-major axes stay close to their initial values, and the eccentricities and inclinations remain small, over exponentially long times for planetary systems with small masses, eccentricities and inclinations.

## Depends on

- [Lagrange–Laplace secular stability theorem for planetary systems](lagrange-laplace-secular-stability.md)
- [Poisson's theorem on the secular invariance of planetary semi-major axes](poisson-secular-invariance-semimajor-axes.md)

## Proof depends on

None.

## Expansion

- Fix the precise definition of steepness and record that convex and quasi-convex functions are steep.
- State the analytic normal-form lemma: near a resonance module, a finite sequence of canonical changes of variables removes non-resonant harmonics up to an exponentially small remainder.
- State the geometric part: a covering of action space by resonant blocks such that steepness forces the actions to leave any fast-drift plane.
- Specialize the exponents for convex $h$ and record the dependence of $a$ and $b$ on $n$.
- Formulate the degenerate planetary version precisely, including the role of the secular part from the Lagrange–Laplace theory in removing the degeneracy.

## Sources

- N. N. Nekhoroshev, An exponential estimate of the time of stability of nearly-integrable Hamiltonian systems, Russian Mathematical Surveys (1977).
- S. Tremaine, *Dynamics of Planetary Systems*, Princeton University Press, 2023.
