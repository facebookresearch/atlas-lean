# Mean-field limit of the Cucker–Smale particle system to the kinetic equation

If the initial empirical measures of Cucker–Smale-type particle systems converge in $W_1$ to a compactly supported measure $f_0$, then at every time $t \ge 0$ the empirical measures converge in $W_1$ to the unique measure solution $f_t$ of the kinetic Cucker–Smale equation, and $W_1(f_t^N, f_t) \le r_N(t)\, W_1(f_0^N, f_0)$ with $r_N$ increasing and $r_N(0) = 1$.

Let $d \ge 1$ and let $H : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d$ satisfy Hypothesis 4.1 of Cañizo–Carrillo–Rosado (locally Lipschitz, $|H(x, v)| \le C(1 + |x| + |v|)$), $H(0, 0) = 0$, and Hypothesis 4.13: for every $T > 0$, $R_0 > 0$, $f \in C([0, T], \mathcal{P}_c(B_{R_0}))$ and initial condition, the characteristic system $\dot{X} = V$, $\dot{V} = -(H \ast f_t)(X, V)$ has a globally defined solution. The Cucker–Smale case is $H(x, v) = w(x)\, v$ with $w(x) = (1 + |x|^2)^{-\gamma}$, $\gamma \ge 0$. For each $N$ take positive weights $m_1^N, \dots, m_N^N$ with $\sum_{i=1}^N m_i^N = 1$ and initial states $(x_i^N(0), v_i^N(0))$, and let $(x_i^N(t), v_i^N(t))_{1 \le i \le N}$ solve the particle system

$$
\dot{x}_i = v_i, \qquad \dot{v}_i = -\sum_{j \ne i} m_j^N\, H\bigl(x_i - x_j,\; v_i - v_j\bigr) \qquad (1 \le i \le N),
$$

that is (since $H(0, 0) = 0$), the characteristic system of the kinetic equation with field $\xi = H \ast f^N$, where $f_t^N = \sum_{i=1}^N m_i^N\, \delta_{(x_i^N(t), v_i^N(t))}$. For $H(x, v) = w(x) v$ and $m_j^N = 1/N$ this is the Cucker–Smale system $\dot{v}_i = \frac{1}{N} \sum_j w(x_i - x_j)(v_j - v_i)$.

**Theorem (Cañizo–Carrillo–Rosado, Lemma 5.1, Corollary 5.2 and Theorem 4.8).** Let $f_0 \in \mathcal{P}_1(\mathbb{R}^d \times \mathbb{R}^d)$ be compactly supported, let $f$ be the unique measure solution of the kinetic Cucker–Smale equation with initial datum $f_0$, in the sense of Definition 4.4, and suppose $\lim_{N \to \infty} W_1(f_0^N, f_0) = 0$.

1. (**Particle solutions.**) For each $N$, $f^N$ is the measure solution with initial condition $f_0^N$.
2. (**Mean-field limit.**) $\lim_{N \to \infty} W_1(f_t^N, f_t) = 0$ for all $t \ge 0$.
3. (**Rate.**) For each $N$, with the function $r_N$ of Theorem 4.8 for the data $f_0^N$ and $f_0$, strictly increasing with $r_N(0) = 1$ and depending only on $H$ and the size of the supports of $f_0^N$ and $f_0$,

    $$
    W_1(f_t^N, f_t) \le r_N(t)\, W_1(f_0^N, f_0) \qquad (t \ge 0).
    $$

## Remarks

The source's claims beyond the statement above. Lemma 5.1 opens "Assume H satisfies the conditions of Theorem 4.14", for the general model (41), $\partial_t f + v \cdot \nabla_x f - \nabla_v \cdot [H[f] f] = 0$; Remark 4.12 states that "the choices $H[f] = (\alpha - \beta|v|^2)v - \nabla U \ast \rho$ and $H[f] = H \ast f$ correspond to (1) and (3), respectively, and that they satisfy Hypothesis 4.11 if we assume the hypotheses of Theorems 3.10 and 4.6 respectively." Section 5.1 opens: "The stability theorems 3.16 and 4.8, or the general version 4.14, give in particular a justification of the approximation of this family of models by a finite set of particles satisfying a system of ordinary differential equations."

## Depends on

- [Kinetic Cucker–Smale equation and its measure solutions](kinetic-vlasov-cucker-smale-alignment-equation.md): the equation and Definition 4.4.
- [Well-posedness and $W_1$ stability of measure solutions to the kinetic Cucker–Smale equation](wellposedness-and-w1-stability-of-kinetic-cucker-smale-measure-solutions.md): the solution $f$ and the function $r$.
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md): the distance $W_1$.

## Proof depends on

- [Well-posedness and $W_1$ stability of measure solutions to the kinetic Cucker–Smale equation](wellposedness-and-w1-stability-of-kinetic-cucker-smale-measure-solutions.md): the stability estimate applied to $f^N$ and $f$.

## Sources

- [J. A. Cañizo, J. A. Carrillo, and J. Rosado, A well-posedness theory in measures for some kinetic models of collective motion, *Math. Models Methods Appl. Sci.* 21 (2011), 515–539](https://doi.org/10.1142/S0218202511005131), Section 4.1, Theorem 4.8; Section 4.2, Hypotheses 4.11 and 4.13, Remark 4.12 and Theorem 4.14; Section 5.1, Lemma 5.1 and Corollary 5.2.
