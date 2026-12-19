# Kinetic Cucker–Smale equation and its measure solutions

The kinetic Cucker–Smale equation transports a phase-space probability measure $f_t$ on $\mathbb{R}^d \times \mathbb{R}^d$ by free streaming in position and a nonlocal velocity-alignment field $H \ast f_t$; Cañizo–Carrillo–Rosado define its measure solutions as push-forwards of the initial measure along the characteristic flow.

Let $d \ge 1$. Following Cañizo–Carrillo–Rosado (Section 2.1, equation (3)), the Cucker–Smale communication rate is $w(x) = (1 + |x|^2)^{-\gamma}$ for some $\gamma \ge 0$, and the **kinetic Cucker–Smale equation** for $f = f(t, x, v)$ is

$$
\partial_t f + v \cdot \nabla_x f = \nabla_v \cdot \bigl[\xi[f]\, f\bigr], \qquad \xi[f]\,(t, x, v) = (H \ast f_t)(x, v) = \iint_{\mathbb{R}^d \times \mathbb{R}^d} H(x - y, v - u)\, df_t(y, u),
$$

with $H(x, v) = w(x)\, v$; the convolution $\ast$ acts in both position and velocity. Section 4.1 treats more generally any $H : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d$ satisfying **Hypothesis 4.1**: $H$ is locally Lipschitz, and $|H(x, v)| \le C(1 + |x| + |v|)$ for some $C > 0$ and all $x, v \in \mathbb{R}^d$.

Fix $T > 0$. For a field $\xi : [0, T] \times \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d$ satisfying **Hypothesis 4.2** (continuous; $|\xi(t, x, v)| \le C(1 + |x| + |v|)$; and for every compact $K \subseteq \mathbb{R}^d \times \mathbb{R}^d$ a constant $L_K > 0$ with $|\xi(t, P_1) - \xi(t, P_2)| \le L_K |P_1 - P_2|$ for $t \in [0, T]$ and $P_1, P_2 \in K$), let $\mathcal{P}_\xi^t(x, v)$ be the solution at time $t$ of the characteristic system

$$
\frac{d}{dt} X = V, \qquad \frac{d}{dt} V = -\xi(t, X, V), \qquad (X(0), V(0)) = (x, v).
$$

Let $\mathcal{P}_1(\mathbb{R}^d \times \mathbb{R}^d)$ be the Borel probability measures with finite first moment, with the Wasserstein distance $W_1$. **Definition 4.4.** Let $H$ satisfy Hypothesis 4.1, let $f_0 \in \mathcal{P}_1(\mathbb{R}^d \times \mathbb{R}^d)$ and $T \in (0, \infty]$. A map $f : [0, T] \to \mathcal{P}_1(\mathbb{R}^d \times \mathbb{R}^d)$ is a **solution** of the equation with initial condition $f_0$ when

1. the field $\xi = H \ast f$ satisfies Hypothesis 4.2, and
2. $f_t = \mathcal{P}_\xi^t \# f_0$ (the push-forward of $f_0$ by $\mathcal{P}_\xi^t$) for every $t \in [0, T]$.

Particle solutions (Section 5.1, Lemma 5.1, stated for the general model (41) of Section 4.2, which contains this equation by Remark 4.12): assume $H(0, 0) = 0$ (as for $H(x, v) = w(x) v$) and **Hypothesis 4.13**, that for every $f \in C([0, T], \mathcal{P}_c(B_{R_0}))$ and every initial condition the characteristic system with $\xi = H \ast f$ has a globally defined solution. Given positive weights $m_1, \dots, m_N$ with $\sum_{i=1}^N m_i = 1$ and a solution $(x_i(t), v_i(t))_{1 \le i \le N}$ on $[0, T]$ of the characteristic system with $\xi = H \ast f^N$, where $f_t^N = \sum_{i=1}^N m_i\, \delta_{(x_i(t), v_i(t))}$, the measure $f^N$ is the solution with initial condition $f_0^N = \sum_{i=1}^N m_i\, \delta_{(x_i(0), v_i(0))}$.

## Remarks

The source's claims beyond the statement above. Ha–Tadmor derive the kinetic model from the particle system with coupling $\lambda$ and kernel $r$ (Section 3.1, (3.6a)–(3.6c)): "We conclude that the one-particle distribution function $f(x, v, t)$ satisfies the Vlasov-type mean-field model, $\partial_t f + v \cdot \nabla_x f + \lambda \nabla_v \cdot Q(f, f) = 0$, $Q(f, f)(x, v, t) := \int_{\mathbb{R}^{2d}} r(x, y)(v_* - v) f(x, v, t) f(y, v_*, t)\, dv_*\, dy$." Section 3.3 opens: "In this section we develop a global existence theory for classical solutions of the Vlasov-type flocking equation".

## Depends on

- [Cucker–Smale flocking model](../../../../Dynamics/smooth-dynamics/synchronization-and-collective-motion/cucker-smale-flocking-model.md): the particle system whose kinetic description this is.
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md): the metric $W_1$ on $\mathcal{P}_1$.

## Proof depends on

None.

## Sources

- [J. A. Cañizo, J. A. Carrillo, and J. Rosado, A well-posedness theory in measures for some kinetic models of collective motion, *Math. Models Methods Appl. Sci.* 21 (2011), 515–539](https://doi.org/10.1142/S0218202511005131), Section 2.1, equation (3); Section 4.1, Hypotheses 4.1–4.2 and Definition 4.4; Section 4.2, Hypothesis 4.13 and Remark 4.12; Section 5.1, Lemma 5.1.
- [S.-Y. Ha and E. Tadmor, From particle to kinetic and hydrodynamic descriptions of flocking, *Kinet. Relat. Models* 1 (2008), 415–435](https://doi.org/10.3934/krm.2008.1.415), Section 3.1, equations (3.6a)–(3.6c); Section 3.3.
