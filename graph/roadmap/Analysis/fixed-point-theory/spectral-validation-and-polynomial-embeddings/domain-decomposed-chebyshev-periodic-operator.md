# Domain-decomposed Chebyshev operator for periodic orbits

Splitting the period interval into subintervals and expanding the orbit in a Chebyshev series on each piece turns the periodic boundary value problem for a polynomial vector field, with a phase condition truncated to finitely many coefficients, into an equivalent zero-finding problem on a product of weighted Chebyshev spaces.

Let $g : \mathbb{R}^n \to \mathbb{R}^n$ be a polynomial vector field of degree $N_g$, $g(u) = \sum_{|\alpha| \le N_g} g_\alpha u^\alpha$ with $g_\alpha \in \mathbb{R}^n$ and multi-indices $\alpha \in \mathbb{N}^n$, $\mathbb{N} = \{0, 1, 2, \dots\}$. Fix $u_0, v_0 \in \mathbb{R}^n$. The source characterizes a periodic orbit by a frequency $\omega > 0$ and a function $u : [0, 1] \to \mathbb{R}^n$ with

$$
\frac{du}{dt} = \frac{1}{\omega} g(u) \quad (t \in [0, 1]), \qquad u(0) = u(1), \qquad \langle v_0, u_0 - u(0) \rangle = 0,
$$

the last equation being a phase condition (van den Berg–Sheombarsing 2021, Section 3, Eq. (3.1)). The operator below replaces this phase condition by a version that uses only the first $N_1 + 1$ Chebyshev coefficients of the first piece.

**1. Pieces and coefficients (same source, Section 3.1, Eqs. (3.2)–(3.4)).** Fix a partition $0 = t_0 < t_1 < \dots < t_m = 1$ and weights $1 < \tilde{\nu}_i < \nu_i$ for $1 \le i \le m$. On $[t_{i-1}, t_i]$ write $u_i = a^i_0 + 2 \sum_{k \ge 1} a^i_k T^i_k$ with $a^i_k \in \mathbb{R}^n$, where $T^i_k$ is the Chebyshev polynomial $T_k$ composed with the increasing affine bijection of $[t_{i-1}, t_i]$ onto $[-1, 1]$, and $a^i = (a^i_k)_{k \ge 0}$ lies in the weighted Chebyshev space $\ell^1_{(\nu_i, n)}$. The Chebyshev coefficients of $g \circ u_i$ are

$$
c^i = c^i(a^i) := \sum_{|\alpha| \le N_g} g_\alpha \, [a^i]_1^{\alpha_1} * \dots * [a^i]_n^{\alpha_n},
$$

with $[a^i]_j := ([a^i_k]_j)_{k \ge 0}$ the $j$-th component sequence and powers taken in the Chebyshev convolution; by the Banach algebra property $c^i$ maps $\ell^1_{(\nu_i, n)}$ into itself, and $(k a^i_k)_{k \ge 0} \in \ell^1_{(\tilde{\nu}_i, n)}$ whenever $a^i \in \ell^1_{(\nu_i, n)}$ (Remark 2).

**2. The operator (same source, Definition 1).** Fix $N_1 \ge 1$. The Chebyshev operator for periodic orbits is $F : \mathbb{R} \times \prod_{i=1}^m \ell^1_{(\nu_i, n)} \to \mathbb{R} \times \prod_{i=1}^m \ell^1_{(\tilde{\nu}_i, n)}$,

$$
F(x) := \big( f_0(a^1), f_1(\omega, a^m, a^1), f_2(\omega, a^1, a^2), \dots, f_m(\omega, a^{m-1}, a^m) \big), \qquad x = (\omega, a^1, \dots, a^m),
$$

where the truncated phase condition is

$$
f_0(a^1) := \langle v_0, u_0 \rangle - \langle v_0, a^1_0 \rangle - 2 \sum_{k=1}^{N_1} (-1)^k \langle v_0, a^1_k \rangle,
$$

and, with the convention $a^0 := a^m$, the matching and differential equations on the $i$-th piece are

$$
f_i(\omega, a^{i-1}, a^i)_0 := a^i_0 - a^{i-1}_0 + 2 \sum_{k \ge 1} \big( (-1)^k a^i_k - a^{i-1}_k \big), \qquad f_i(\omega, a^{i-1}, a^i)_k := \omega k \, a^i_k - \frac{t_i - t_{i-1}}{4} \big( c^i_{k-1} - c^i_{k+1} \big) \quad (k \ge 1).
$$

Since $u_1(0) = a^1_0 + 2 \sum_{k \ge 1} (-1)^k a^1_k$, the equation $f_0(a^1) = 0$ differs from the exact phase condition $\langle v_0, u_0 - u_1(0) \rangle = 0$ by the omitted term $2 \sum_{k > N_1} (-1)^k \langle v_0, a^1_k \rangle$; the source makes this truncation deliberately, to simplify the estimates.

**3. Equivalence (same source, Proposition 4).** Let $\omega > 0$ and $a^i \in \ell^1_{(\nu_i, n)}$ for $1 \le i \le m$, and let $u_1, \dots, u_m$ be the corresponding Chebyshev series. Then $F(\omega, a^1, \dots, a^m) = 0$ if and only if all of the following hold:

- each $u_i$ solves $du_i/dt = g(u_i)/\omega$ on $[t_{i-1}, t_i]$;
- consecutive pieces agree at the grid points, $u_i(t_{i-1}) = u_{i-1}(t_{i-1})$ for $2 \le i \le m$, and $u_1(0) = u_m(1)$;
- the truncated phase condition $f_0(a^1) = 0$ holds.

In that case the pieces join to a solution $u$ of $du/dt = g(u)/\omega$ on $[0, 1]$ with $u(0) = u(1)$; equivalently, $v(t) := u(\omega t)$ extends to a $1/\omega$-periodic solution of $\dot{v} = g(v)$. This solution may be constant (an equilibrium of $g$, for instance the zero solution when all coefficients vanish and $g(0) = 0$, $u_0 = 0$); when it is nonconstant it traces a periodic orbit of $g$.

## Depends on

- [Weighted Chebyshev Banach algebra l^1_nu](../radii-polynomial-and-pde-cap/weighted-chebyshev-banach-algebra-l1-nu.md)

## Proof depends on

- [Weighted Chebyshev Banach algebra l^1_nu](../radii-polynomial-and-pde-cap/weighted-chebyshev-banach-algebra-l1-nu.md)

## Remarks

The source's claims beyond the statement above. Van den Berg and Sheombarsing adapt the same construction to a connecting orbit of the Lorenz system posed on $[0, 1]$ with a fixed integration time $L$: the periodicity and phase equations are replaced by the conditions $u(0) = P(\alpha)$ and $u(1) = Q(\Theta_\mu(\phi))$, where $P$ and $Q$ are validated parameterizations of the local unstable and stable manifolds and $\Theta_\mu$ restricts $Q$ to a circle, and the unknowns $(\phi, \alpha)$ replace the frequency (Section 5.4, Eqs. (5.3)–(5.4)). They choose the grid by a heuristic that equalizes the Chebyshev decay rates on the subintervals using estimated complex singularities of the orbit (Section 4).

## Sources

- J. B. van den Berg and R. Sheombarsing, *Rigorous numerics for ODEs using Chebyshev series and domain decomposition*, J. Comput. Dyn. 8(3) (2021), 353–401, Section 3, Eq. (3.1), Section 3.1, Eqs. (3.2)–(3.4), Definition 1, Remark 2 and Proposition 4, Section 4, and Section 5.4, Eqs. (5.3)–(5.4), [DOI:10.3934/jcd.2021015](https://doi.org/10.3934/jcd.2021015).
