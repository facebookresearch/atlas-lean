# Well-posedness and $W_1$ stability of measure solutions to the kinetic Cucker–Smale equation

For a velocity-alignment kernel $H$ that is locally Lipschitz with linear growth, Cañizo–Carrillo–Rosado prove that every compactly supported initial measure has a unique compactly supported measure solution of the kinetic Cucker–Smale equation, and that two solutions satisfy $W_1(f_t, g_t) \le r(t)\, W_1(f_0, g_0)$.

Let $d \ge 1$ and let $H : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d$ satisfy Hypothesis 4.1 of Cañizo–Carrillo–Rosado: $H$ is locally Lipschitz and $|H(x, v)| \le C(1 + |x| + |v|)$ for some $C > 0$ and all $x, v$. The Cucker–Smale case is $H(x, v) = w(x)\, v$ with $w(x) = (1 + |x|^2)^{-\gamma}$, $\gamma \ge 0$. Solutions are those of Definition 4.4, as on the page [Kinetic Cucker–Smale equation and its measure solutions](kinetic-vlasov-cucker-smale-alignment-equation.md): $f_t = \mathcal{P}_\xi^t \# f_0$ along the characteristic flow of $\xi = H \ast f$. $B_R$ denotes the ball of radius $R$ centred at $0$.

**Theorem (Cañizo–Carrillo–Rosado, Theorems 4.6 and 4.8).**

1. (**Existence and uniqueness.**) For every $T > 0$ and every compactly supported $f_0 \in \mathcal{P}_1(\mathbb{R}^d \times \mathbb{R}^d)$ there is a unique solution $f \in C([0, T], \mathcal{P}_1(\mathbb{R}^d \times \mathbb{R}^d))$ with initial condition $f_0$. It stays compactly supported: there are $R_x, R_v$, depending on $T$, $H$ and the support of $f_0$, with $\operatorname{supp}(f_t) \subset B_{R_x} \times B_{R_v}$ for all $t \in [0, T]$.
2. (**Stability in $W_1$.**) Let $f_0, g_0 \in \mathcal{P}_1(\mathbb{R}^d \times \mathbb{R}^d)$ be compactly supported, and let $f, g$ be the solutions given by part 1 with initial data $f_0$ and $g_0$. There is a strictly increasing function $r : [0, \infty) \to \mathbb{R}_0^+$ with $r(0) = 1$, depending only on $H$ and the size of the supports of $f_0$ and $g_0$, such that

    $$
    W_1(f_t, g_t) \le r(t)\, W_1(f_0, g_0) \qquad (t \ge 0).
    $$

## Remarks

The source's claims beyond the statement above. Remark 4.9 (Section 4.1), for the kinetic Cucker–Smale equation "in which $H(x, v) = w(x)v$": "A tedious but straightforward computation leads to a rate $r(t)$ in the stability result which is exponentially increasing. Indeed, if we follow the steps of the proof of Theorem 3.16 for the particular case of the Cucker-Smale model we can see that, since $R_x$ and $R_v$ are not increasing with time, the numbers $C_1$ and $C_2$ that appear there can be chosen independently of time, whence $r(t)$ shall grow at most exponentially."

## Depends on

- [Kinetic Cucker–Smale equation and its measure solutions](kinetic-vlasov-cucker-smale-alignment-equation.md): the equation, Hypothesis 4.1 and the notion of solution.
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md): the distance $W_1$.

## Proof depends on

- [Kantorovich–Rubinstein formula](../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md): the two expressions (5)–(6) for $W_1$ used in the estimates.
- [Triangle inequality for the Wasserstein distance](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-triangle.md): splitting $W_1(f_t, g_t)$ through an intermediate push-forward.
- [Gronwall inequality in integral form](../../../ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md): closing the integral estimate (proof of Theorem 3.16, which Theorem 4.8 follows).

## Sources

- [J. A. Cañizo, J. A. Carrillo, and J. Rosado, A well-posedness theory in measures for some kinetic models of collective motion, *Math. Models Methods Appl. Sci.* 21 (2011), 515–539](https://doi.org/10.1142/S0218202511005131), Section 4.1, Hypothesis 4.1, Theorems 4.6 and 4.8, Remark 4.9; Section 3.4, proof of Theorem 3.16.
