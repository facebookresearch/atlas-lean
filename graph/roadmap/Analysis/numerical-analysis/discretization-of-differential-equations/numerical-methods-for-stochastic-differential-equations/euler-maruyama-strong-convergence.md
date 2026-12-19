# Strong convergence of the Euler–Maruyama scheme

This node is still to be broken down. It covers the strong rate $1/2$ of the Euler–Maruyama scheme, including a mean-square bound for its continuous interpolation.

Fix $T > 0$ and consider a real stochastic differential equation on $[0, T]$,

$$dX_t = a(t, X_t)\,dt + b(t, X_t)\,dB_t,$$

with $B$ a standard Brownian motion. Assume each of $c = a$ and $c = b$ satisfies, for one constant $L < \infty$ and all $t, t' \in [0, T]$ and $x, x' \in \mathbb{R}$,

$$|c(t, x) - c(t, x')| \le L |x - x'|, \qquad |c(t, x)| \le L(1 + |x|), \qquad |c(t, x) - c(t', x)| \le L |t - t'|.$$

These are global Lipschitz and linear growth conditions in the state, and a uniform Lipschitz condition in time. For a square-integrable initial value independent of $B$, they ensure a unique strong solution (Larsson, Theorem 1). The autonomous, deterministic-initial-value case is [Strong solutions of SDEs with Lipschitz coefficients](../../../../Probability/stochastic-calculus/sde-lipschitz-exists-unique.md).

For an integer $N \ge 1$ with $N \ge T$, put $\Delta = T/N$ (so $\Delta \le 1$) and $t_k = k\Delta$. The *Euler–Maruyama scheme* is

$$\widehat X_{t_{k+1}} = \widehat X_{t_k} + a(t_k, \widehat X_{t_k})\,\Delta + b(t_k, \widehat X_{t_k})\,(B_{t_{k+1}} - B_{t_k}), \qquad k = 0, \dots, N-1,$$

driven by the same Brownian motion as $X$. Its continuous interpolation on $t \in [t_k, t_{k+1}]$ is

$$\widehat X_t = \widehat X_{t_k} + a(t_k, \widehat X_{t_k})(t - t_k) + b(t_k, \widehat X_{t_k})(B_t - B_{t_k}).$$

**Theorem.** Assume the conditions above. Let the pair $(X_0, \widehat X_0)$ be independent of $B$, with $\mathbb{E}|X_0|^2 \le M < \infty$ and $\mathbb{E}|\widehat X_0 - X_0|^2 \le K\Delta$ for constants $M, K$ independent of $\Delta$. Then there is $C = C(L, K, M, T) < \infty$, independent of $\Delta$, such that

$$\mathbb{E}\!\left[\sup_{0 \le t \le T}|\widehat X_t - X_t|^2\right] \le C\Delta,$$

and, in particular,

$$\mathbb{E}|\widehat X_T - X_T| \le \sqrt{C}\,\Delta^{1/2}.$$

Thus the scheme has [strong order of convergence](strong-and-weak-order-of-convergence.md) $1/2$. With exact initial values, the deterministic [Euler method](../euler-method/README.md) has order $1$. Markov's inequality gives $\mathbb{P}(|\widehat X_T - X_T| > \epsilon) \le \sqrt{C}\,\Delta^{1/2}/\epsilon$ for $\epsilon > 0$.

## Expansion

A good expansion has pages for the scheme and its continuous interpolation; existence and second-moment bounds for the time-dependent equation; the mean-square increment estimate $\mathbb{E}|X_t - X_s|^2 \le C|t-s|$ (Larsson, Theorem 4); and the strong-error estimate (Theorem 5). The proof bounds the interpolation's drift and diffusion errors using the Lipschitz conditions, the Itô isometry and Doob's $L^2$ maximal inequality. For $\phi(t) = \mathbb{E}[\sup_{0 \le s \le t}|\widehat X_s-X_s|^2]$, it obtains $\phi(t) \le C\Delta + C\int_0^t \phi(s)\,ds$ and applies the integral Gronwall inequality. Cauchy–Schwarz gives the terminal $L^1$ bound.

## Depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../../../../Probability/stochastic-calculus/sde-lipschitz-exists-unique.md), for the autonomous, deterministic-initial-value setting.
- [Strong and weak order of convergence](strong-and-weak-order-of-convergence.md)

## Proof depends on

- [Itô isometry for progressive integrands](../../../../Probability/stochastic-calculus/it-integral/lintegral-ito-integral-sq-of-is-progress.md)
- [Doob's $L^2$ maximal inequality in continuous time](../../../../Probability/martingales/doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md)
- [Gronwall inequality in integral form](../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Cauchy–Schwarz inequality](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), applied to the terminal error and the constant $1$.

## Sources

- S. Larsson, *Numerical Methods for Stochastic ODEs*, Chalmers University of Technology, Halmstad course notes, revised February 10, 2009, <https://www.math.chalmers.se/~stig/underv/halmstad/NumericalLectureNotes.pdf>: §1.1, conditions (4)–(5), Theorem 1 (existence, uniqueness and moments) and Theorem 4 (mean-square increments); §1.2, mesh restriction (16), scheme and interpolation (19)–(21), time regularity (22), and Theorem 5 with its proof, hypotheses (23)–(24) and bounds (25)–(26).
- D. J. Higham, An algorithmic introduction to numerical simulation of stochastic differential equations, *SIAM Review* 43 (2001), 525–546, author copy <https://www.maths.ed.ac.uk/~dhigham/Publications/P42.pdf>: §4, Euler–Maruyama (4.3); §5, strong order (5.1), comparison with deterministic Euler and the Markov-inequality bound.
