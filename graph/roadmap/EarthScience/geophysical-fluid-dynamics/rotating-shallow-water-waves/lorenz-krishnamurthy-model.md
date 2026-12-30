# The conservative Lorenz–Krishnamurthy wave model

This truncation of [shallow water on the $f$-plane](f-plane-and-beta-plane-shallow-water-equations.md) couples three slow Rossby-wave amplitudes $u,v,w$ to two fast inertia-gravity variables $x,y$. Let $b>0$ be the rotational Froude number, $R>0$ the Rossby number, and set

$$
\varepsilon=\frac{bR}{\sqrt{1+b^2}}.
$$

The **conservative Lorenz–Krishnamurthy model** for the five real variables is the following system, with dots denoting differentiation in time $t$:

$$
\begin{aligned}
\dot u&=-vw+\varepsilon bvy, & \dot v&=uw-\varepsilon buy, & \dot w&=-uv,\\
\varepsilon\dot x&=-y, & \varepsilon\dot y&=x+buv.
\end{aligned}
$$

The regime for slow balance here has fixed $b$ of order one and $R\downarrow0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Vanneste, [*Inertia-gravity-wave generation by balanced motion: revisiting the Lorenz–Krishnamurthy model*](https://webhomes.maths.ed.ac.uk/~vanneste/papers/lk2.pdf), Journal of the Atmospheric Sciences 61 (2004), 224–234; June 2003 revision. Section 1, pp. 3–4, identifies the modes and defines $\varepsilon$ in (1.1). Section 2, pp. 6–7, (2.1) and the next two paragraphs give the five equations, the scaling of $x,y$ and the small-$R$ regime. This page takes positive $b,R$ and keeps those variables and time units unchanged.
- J. Vanneste, [*Exponential smallness of inertia-gravity-wave generation at small Rossby number*](https://webhomes.maths.ed.ac.uk/~vanneste/papers/seattlejas.pdf), Journal of the Atmospheric Sciences 65 (2008), 1622–1637; author PDF dated 2 April 2007, §3.2, pp. 17–18. The paragraph introducing (3.12) describes the heuristic $f$-plane origin. Equation (3.12) is the five-variable system used here, not the pendulum formulation (3.13)–(3.16).
