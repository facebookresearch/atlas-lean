# Sharp frame count for constant-velocity transport streams

In $\mathbb R^d$, $d\ge1$, let $\tau_a\mu$ denote the measure translated by $a$ (mass at $x$ moves to $x+a$). At a known time $t$ observe the **whole spatial measure**

$$Y(t)=\sum_{\ell=1}^r\tau_{t v_\ell}\mu_\ell.$$

Each component solves constant-velocity transport, $\partial_t u_\ell+v_\ell\cdot\nabla u_\ell=0$. The velocity vectors are real, constant and pairwise distinct; each initial profile $\mu_\ell$ is a nonzero finite positive Borel measure. The number $r$ is unknown but satisfies $0\le r\le m$, where $m\ge1$ is given. Equal velocities must first be merged, since their separate profiles can never be distinguished. Component labels have no meaning apart from their velocities. No common shape, support bound, moment condition or speed bound is assumed.

- **Unknown velocities:** any $2m$ distinct real sampling times determine $r$ and every pair $(v_\ell,\mu_\ell)$ up to permutation. Conversely, for *any* prescribed $2m-1$ distinct times there are two different models with exactly $m$ streams, disjoint velocity lists and nonnegative smooth compactly supported densities giving identical frames at all those times. Both models can have total mass one.
- **Known velocities:** for a specified list of $m$ distinct vectors, any $m$ distinct times determine the profiles. For *every* such velocity list and every $m-1$ prescribed distinct times, different lists of nonzero nonnegative smooth compactly supported profiles on those very velocities can have the same observations.
- **Equally spaced frames:** at times $t_0+jh$, $0\le j<2m$, $h>0$, put $y_j(\xi)=\widehat{Y(t_0+jh)}(\xi)$. The largest rank over $\xi\in\mathbb R^d$ of the Hankel matrix $H_m(\xi)=(y_{i+j}(\xi))_{0\le i,j<m}$ is the actual stream count. A polynomial computed from the observations gives all velocity vectors, not just their projections onto one line; the profiles then follow by linear inversion and continuity. This is exact identification, not a uniform stability estimate for the polynomial roots.

The uniqueness assertions hold even for finite signed real profiles (nonzero after merging). Positivity is useful for the stated reconstruction near zero frequency and is retained in both sharpness examples.

## Depends on

- [Characteristic function of a measure](../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md): write $\widehat\mu(\xi)=\int e^{-i\xi\cdot x}\,d\mu(x)$, the characteristic function at the negative argument.
- [Finite Hankel matrix](../../../LinearAlgebra/special-matrices/hankel-matrices/hankel-fin.md): in the equally spaced case the statement reads the stream count from the finite Hankel matrices $H_n=(y_{i+j})_{0\le i,j<n}$ built from the transforms $y_j$ of the frames at times $t_0+jh$.

## Proof depends on

- [Fourier transforms determine finite signed measures](../../../MeasureTheory/measures/signed-measure-fourier-uniqueness/eq-of-integral-exp-eq.md)
- [Observability of discrete-time linear systems over a finite horizon](observability-rank-condition-discrete-time.md)

## Expansion

A good expansion links:

- a page stating that the Fourier transform of a finite signed measure on $\mathbb R^d$ is continuous and that translation by $a$ multiplies it by $e^{-i\xi\cdot a}$ (for functions of one variable: Ivrii, §5.2.1, Theorem 5.2.3(i), printed pp. 185–186);
- a page defining the translate $\tau_a\mu$ of a measure on $\mathbb R^d$ and showing that $t\mapsto\tau_{tv}\mu$ solves $\partial_tu+v\cdot\nabla u=0$ in the sense of distributions;
- a page stating that for $s$ distinct times $t_j$ and $s$ distinct vectors $w_\ell$ the determinant of $(e^{-it_jw_\ell\cdot\xi})_{j,\ell}$ is nonzero on a dense open set of $\xi\in\mathbb R^d$;
- a page on the factorization $H_n=V_n\operatorname{diag}(b_\ell)V_n^{\mathsf T}$ of the Hankel matrix of $y_j=\sum_\ell b_\ell z_\ell^j$, and, when the nodes $z_\ell$ are distinct and the coefficients $b_\ell$ are nonzero, on recovering the nodes as the roots of the polynomial solving $H_rq=-(y_r,\ldots,y_{2r-1})^{\mathsf T}$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=37), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §§2.1.1–2.1.2, (2.1.1)–(2.1.5), printed pp. 27–28, for one-dimensional characteristics and translated initial data; Definition 5.2.A.1, printed p. 189, for the multidimensional Fourier convention. The main result is derived here.
