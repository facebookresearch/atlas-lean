# Linear determinacy of spreading speeds in cooperative reaction–diffusion systems

For a cooperative reaction–diffusion system with a single invader, the spreading speeds of compactly supported invasions are bounded below by the speeds of the linearization at $0$. Under two further conditions they are equal to the linear speed of the invader.

**Setting.** Let $n \ge 1$ species interact through smooth ($C^\infty$) kinetics $f : \mathbb{R}^n \to \mathbb{R}^n$ with $f(0) = 0$ and $f(\beta) = 0$ for some [strongly positive](strongly-positive.md) $\beta \gg 0$. Assume:
- no other strongly positive equilibrium $\nu \le \beta$ exists, that is, $f(\nu) \ne 0$ for $\nu \gg 0$ with $\nu \le \beta$ and $\nu \ne \beta$;
- $f$ is cooperative on $\mathcal{V}_\beta = \{p : 0 \le p \le \beta\}$: its off-diagonal partial derivatives are nonnegative there.

Let $D = \mathrm{diag}(d)$ with $d \gg 0$, and let $J = f'(0)$. The [mode matrix](mode-matrix.md) is $J + \mu^2 D$. The *Frobenius data* are a nonempty ordered partition of the species into blocks $1, \dots, k$ with the following properties:
- $J$ is block lower-triangular;
- each diagonal block is irreducible after a diagonal shift;
- $\gamma_b(\mu)$, for every $\mu \ge 0$, is an eigenvalue of block $b$ of the mode matrix with a strictly positive eigenvector ([Frobenius data](is-frobenius-data.md)).

The [linear speed](linear-speed.md) of block $b$ is $c_b = \inf_{\mu > 0} \gamma_b(\mu)/\mu$, in the extended reals, and $c_f = \max_b c_b$ is the [fastest linear speed](fastest-linear-speed.md).

A [solution](is-solution-2.md) of $p_t = f(p) + D p_{xx}$ on $\mathbb{R}$ is a bounded classical solution for $t \ge 0$:
- it is continuous up to $t = 0$ with values in $\mathcal{V}_\beta$;
- for $t > 0$ it is twice differentiable in $x$, with continuous derivatives, and differentiable in $t$, where the equation holds.

For a strongly positive seed $\eta \le \beta$ and a length $L$, [admissible initial data](is-admissible-initial-data.md) are compactly supported, take values in $\mathcal{V}_\beta$, and are at least $\eta$ on some interval of length $L$.

The [slowest spreading speed](is-slowest-spreading-speed.md) $c^*$ of a solution $p$ is defined by two conditions, for every $\varepsilon > 0$:
- $\sup_{|x| \le (c^*-\varepsilon)t}(\beta_i - p_i(t,x)) \to 0$ for every $i$;
- $\sup_{|x| \ge (c^*+\varepsilon)t} p_i(t,x) \to 0$ for some $i$.

The [fastest spreading speed](is-fastest-spreading-speed.md) $c^*_f$ is defined by two conditions, for every $\varepsilon > 0$:
- $\sup_{|x| \ge (c^*_f+\varepsilon)t} p_i(t,x) \to 0$ for every $i$;
- $\limsup_{t\to\infty} \inf_{|x| \le (c^*_f-\varepsilon)t} p_i(t,x) > 0$ for some $i$.

The suprema are real suprema, $0$ on an empty set; the infima are extended-real infima, $+\infty$ on an empty set.

**Theorem** (Weinberger, Lewis and Li; Hrynkiv and Koshkin's Theorem 1). Assume:

- (I) $\gamma_1(0) > 0$, $\gamma_b(0) < \gamma_1(0)$ for every block $b > 1$, and $J\zeta_0 = \gamma_1(0)\zeta_0$ for some $\zeta_0 \gg 0$.

Then there are reals $c^* \le c^*_f$ with $c_1 \le c^*$ and $c_f \le c^*_f$ with the following property. For every strongly positive seed $\eta \le \beta$ there is $L > 0$ such that every solution with admissible initial data for $\eta$ and $L$ has slowest spreading speed $c^*$ and fastest spreading speed $c^*_f$. Assume further:

- (II) the infimum $c_1 = \gamma_1(\bar\mu)/\bar\mu$ is attained at some $\bar\mu > 0$, with $\gamma_b(\bar\mu) < \gamma_1(\bar\mu)$ for every $b > 1$;
- (III) $f(\rho\zeta) \le \rho\, J\zeta$ for all $\rho > 0$, where $\zeta \gg 0$ satisfies $(J + \bar\mu^2 D)\zeta = \gamma_1(\bar\mu)\zeta$.

Then the system is **linearly determinate**:

$$
c^*_f = c^* = c_f = c_1 = \frac{\gamma_1(\bar\mu)}{\bar\mu}.
$$

## Remarks

The source's claims beyond the statement above.

**The source's version.** Hrynkiv and Koshkin state the first condition as I): $\gamma_{1}(0)>0$, with an eigenvector $\zeta_{1}(0)\gg 0$ that is strictly positive (Section 1, Theorem 1), where $\zeta_{i}(\mu)$ denotes the associated eigenvector of the whole matrix $C_{\mu}$, whose entries need not all be positive (Section 1). The source states (I) without the separation $\gamma_i(0) < \gamma_1(0)$ for $i > 1$. It glosses the three conditions as follows: the first says there is one invader, whose density grows when starting from an initial density of zero; the second requires the invader's minimal block speed to dominate each other species' minimal block speed; and III) says, roughly, that growth rates fall as population density rises (there is no Allee effect), at any rate along the invader's eigenvector (Section 1, after Theorem 1, p. 5). It obtains the theorem from [8, 13] (Section 1), and it mentions a fundamental hypothesis of [13] that rules out multiple invaders (Section 2). Its reference [13], Weinberger, Lewis and Li, assume for reaction–diffusion systems that the Jacobian matrix at $0$ is in Frobenius form, that the first diagonal block, the upper left one, has a positive principal eigenvalue $\gamma_1(0)$, strictly greater than the principal eigenvalues $\gamma_\sigma(0)$ of the remaining diagonal blocks, and that some nonzero entry lies to the left of every diagonal block except the first (Section 4, Hypotheses 4.1, v, p. 205).

## Sources

- Hans F. Weinberger, Mark A. Lewis, Bingtuan Li, "Analysis of linear determinacy for spread in cooperative models", Journal of Mathematical Biology 45 (2002), 183–218, <https://doi.org/10.1007/s002850200145>. The linear-determinacy theorem for cooperative reaction–diffusion systems; Hypotheses 4.1 v, p. 205.
- Volodymyr Hrynkiv, Sergiy Koshkin, "Invasion waves in the presence of a mutualist", Mathematical Methods in the Applied Sciences 37 (2014), 2185–2197, <https://doi.org/10.1002/mma.2964>. Published version of arXiv:1705.05474, cited next; locators there refer to the arXiv version.
- Volodymyr Hrynkiv, Sergiy Koshkin, "Invasion waves in the presence of a mutualist", arXiv:1705.05474v1 (2017): Section 1, Theorem 1 (from Weinberger, Lewis and Li) and the comment after it; Section 2, on multiple invaders. <https://doi.org/10.48550/arXiv.1705.05474>
