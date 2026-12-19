# Strong error bound for the Euler–Maruyama scheme

Fix $T > 0$ and let $a, b : [0, T] \times \mathbb{R} \to \mathbb{R}$. Assume that each of $c = a$ and $c = b$ satisfies, for one constant $L < \infty$ and all $t, t' \in [0, T]$ and $x, x' \in \mathbb{R}$,

$$|c(t, x) - c(t, x')| \le L|x - x'|, \qquad |c(t, x)| \le L(1 + |x|), \qquad |c(t, x) - c(t', x)| \le L|t - t'|.$$

These are global Lipschitz and linear growth conditions in the state and a uniform Lipschitz condition in time; together they make $a$ and $b$ continuous, since $|c(t, x) - c(t', x')| \le L|t - t'| + L|x - x'|$.

Let $B = (B_t)_{t \in [0, T]}$ be a real Brownian motion with continuous paths, and let $X_0$ and $\widehat X_0$ be real random variables on the same probability space such that the pair $(X_0, \widehat X_0)$ is independent of $B$ and $\mathbb{E}|X_0|^2 < \infty$. Let $X$ be the solution of

$$dX_t = a(t, X_t)\,dt + b(t, X_t)\,dB_t, \qquad t \in [0, T],$$

with initial value $X_0$, as in [Strong solutions of time-dependent Lipschitz SDEs with a random initial value](lipschitz-sde-with-random-initial-value.md). For an integer $N \ge 1$ with $N \ge T$, put $\Delta = T/N$ (so $\Delta \le 1$) and $t_k = k\Delta$, and let $(\widehat X_t)_{t \in [0, T]}$ be the continuous interpolation of the [Euler–Maruyama scheme](euler-maruyama-scheme.md) with step $\Delta$, driven by the same $B$ and started at $\widehat X_0$.

**Theorem.** For all constants $L, K, M \ge 0$ and $T > 0$ there is $C = C(L, K, M, T) < \infty$ with the following property. Whenever the data above satisfy the conditions with the constant $L$, $\mathbb{E}|X_0|^2 \le M$ and $\mathbb{E}|\widehat X_0 - X_0|^2 \le K\Delta$, then

$$\mathbb{E}\Bigl[\sup_{0 \le t \le T}|\widehat X_t - X_t|^2\Bigr] \le C\Delta,$$

and, in particular,

$$\mathbb{E}|\widehat X_{t_k} - X_{t_k}| \le \sqrt{C}\,\Delta^{1/2} \qquad (k = 0, \dots, N),$$

so that $\mathbb{E}|\widehat X_T - X_T| \le \sqrt{C}\,\Delta^{1/2}$. The constant $C$ does not depend on $N$, on the coefficients beyond $L$, or on the initial values beyond $K$ and $M$.

Since $\sqrt{C}\,\Delta^{1/2} = \sqrt{CT}\,N^{-1/2}$, a family of schemes with initial values $\widehat X_0 = \widehat X_0^{(N)}$ satisfying the hypotheses with one $K$ has [strong order of convergence](strong-and-weak-order-of-convergence.md) $1/2$ at time $T$, with $N_0 = \lceil T \rceil$. The hypotheses allow $\widehat X_0 = X_0$ (take $K = 0$), and for $T \le 1$ the restriction $N \ge T$ is only $N \ge 1$. At $t = 0$ the bound reduces to the hypothesis $\mathbb{E}|\widehat X_0 - X_0|^2 \le K\Delta$. The independence of the pair $(X_0, \widehat X_0)$ from $B$ is this page's convention; Larsson does not state a condition on the joint law of the two initial values.

## Remarks

The source's claims beyond the statement above.

- Larsson (§1.2, Theorem 5 with (16) and (22)–(26)) proves the bound on a general mesh whose maximal step $h$ is at most $1$, with $h$ in place of $\Delta$; this page takes the uniform mesh. He restates it as $\bigl\|\sup_{0 \le t \le T}|\widehat X_t - X_t|\bigr\|_{L^2} \le C h^{1/2}$, (27), and notes that, because of Gronwall's lemma, the constant grows exponentially with $T$.
- Larsson (§1.2, after (27)) notes that in the deterministic case $b = 0$ the same proof gives $\sup_{0 \le t \le T}|\widehat X_t - X_t| \le C h$, the classical order $1$ of [Euler's method](../euler-method/README.md).
- Higham (§5, (5.1)–(5.3)) states that the scheme has strong order $1/2$ under suitable conditions on the coefficients, while with no noise term and a constant initial value the deterministic order is $1$. On p. 537 he combines strong order $1/2$ with Markov's inequality: the error at a fixed grid time is at least $\Delta^{1/4}$ with probability at most a constant times $\Delta^{1/4}$.

## Depends on

- [Euler–Maruyama scheme and its continuous interpolation](euler-maruyama-scheme.md)
- [Strong solutions of time-dependent Lipschitz SDEs with a random initial value](lipschitz-sde-with-random-initial-value.md)
- [Existence of Brownian motion](../../../../Probability/stochastic-calculus/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md), whose statement gives the defining properties of a Brownian motion.
- [Strong and weak order of convergence](strong-and-weak-order-of-convergence.md)

## Proof depends on

- [Mean-square increments of solutions of Lipschitz SDEs](sde-mean-square-increment-bound.md), for $\mathbb{E}|X_s - X_{t_k}|^2 \le C(s - t_k)$.
- [Itô isometry for progressive integrands](../../../../Probability/stochastic-calculus/it-integral/lintegral-ito-integral-sq-of-is-progress.md)
- [Doob's $L^2$ maximal inequality in continuous time](../../../../Probability/martingales/doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md)
- [Gronwall inequality in integral form](../../../ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md), applied to $\phi(t) = \mathbb{E}\bigl[\sup_{0 \le s \le t}|\widehat X_s - X_s|^2\bigr]$.
- [Cauchy–Schwarz inequality](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), for the drift integral and for the terminal $L^1$ bound against the constant $1$.

## Sources

- S. Larsson, *Numerical Methods for Stochastic ODEs*, Chalmers University of Technology, Halmstad course notes, revised February 10, 2009, <https://www.math.chalmers.se/~stig/underv/halmstad/NumericalLectureNotes.pdf>: §1.1, conditions (4)–(5); §1.2, the mesh restriction (16), the interpolation (20)–(21), the time condition (22), Theorem 5 with hypotheses (23)–(24), bounds (25)–(26) and its proof, and the discussion after (27).
- D. J. Higham, An algorithmic introduction to numerical simulation of stochastic differential equations, *SIAM Review* 43 (2001), 525–546, author copy <https://www.maths.ed.ac.uk/~dhigham/Publications/P42.pdf>: §5, strong order (5.1)–(5.3), the comparison with the deterministic case, and the Markov-inequality consequence on p. 537.
