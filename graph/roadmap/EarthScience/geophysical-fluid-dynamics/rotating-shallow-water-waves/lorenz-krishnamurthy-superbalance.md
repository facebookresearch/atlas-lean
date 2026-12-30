# The Lorenz–Krishnamurthy superbalance equation

Fix the parameters $b,\varepsilon>0$ of the [conservative Lorenz–Krishnamurthy model](lorenz-krishnamurthy-model.md). Let $X,Y$ be continuously differentiable real functions on an open set $D\subseteq\mathbb R^3$ of slow states $s=(u,v,w)$. Suppose the graph $x=X(s)$, $y=Y(s)$ is locally invariant: from each point on it the solution stays on it for a time interval about the initial time.

Write the slow velocity on this graph as

$$
V(s)=\big(-vw+\varepsilon bvY(s),\;uw-\varepsilon buY(s),\;-uv\big).
$$

Then throughout $D$ the functions giving the fast variables must satisfy the **superbalance equation**

$$
\varepsilon V\cdot\nabla X=-Y,\qquad
\varepsilon V\cdot\nabla Y=X+buv,
$$

where the gradients are with respect to $s$.

## Depends on

- [The conservative Lorenz–Krishnamurthy wave model](lorenz-krishnamurthy-model.md)

## Proof depends on

- [Fréchet derivative of a composition](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md) for $X(s(t))$ and $Y(s(t))$ along a trajectory.

## Remarks

The source's claims beyond the statement above. Vanneste notes that some periodic solutions satisfy superbalance exactly but are not slow (2008, *Exponential smallness*, §3.2, p. 20). In the 2004 calculation the leading slow orbit is $(u,v,w)=(\operatorname{sech}t,-\tanh t,-\operatorname{sech}t)$. The balanced expansion, not the full motion, is centred at $t=0$ by taking $u,w,y$ even and $v,x$ odd. The incoming fast amplitude $C$ is set to zero at a negative time (§2, pp. 7–10, (2.2)–(2.6)). In this convention, for fixed $b$ of order one, $\varepsilon\downarrow0$ and fixed positive $t$ of order one after the passage, the formal prediction for the fast part of $x$ is $-2\pi\kappa(b)\varepsilon^{-2}e^{-\pi/(2\varepsilon)}\cos(t/\varepsilon)$ to leading order (§1, p. 5; §2, p. 10, (2.6); §3, pp. 13–14, (3.5)–(3.8) and the phase following (3.8)). Numerical iteration of the inner recurrence with Richardson extrapolation suggests zeros of $\kappa(b)$, indicating cancellation of that leading term, not necessarily of all wave emission (§3, pp. 15–16, Fig. 4). Vanneste interprets spontaneous waves arising from balanced motion as an obstruction to exact invariance for this model's slow manifold (2004, §1, p. 3).

## Sources

- J. Vanneste, [*Asymptotics of a slow manifold*](https://webhomes.maths.ed.ac.uk/~vanneste/papers/asyslomani_rev.pdf), SIAM Journal on Applied Dynamical Systems 7 (2008), 1163–1190; author PDF dated 5 June 2008. Section 2.1, p. 4, (2.1)–(2.5), gives the vector field. Section 2.2, p. 5, introduces the graph in (2.12) and obtains (2.13)–(2.14) by eliminating time derivatives. This page states that calculation as a necessary condition for a locally invariant $C^1$ graph on an open domain. It holds $\varepsilon$ fixed and writes $Y(s)$ for the graph value of $y$ in the slow velocity.
- J. Vanneste, [*Inertia-gravity-wave generation by balanced motion: revisiting the Lorenz–Krishnamurthy model*](https://webhomes.maths.ed.ac.uk/~vanneste/papers/lk2.pdf), Journal of the Atmospheric Sciences 61 (2004), 224–234; June 2003 revision. Section 1, pp. 3–5, gives the interpretation of spontaneous emission and the time restriction. Section 2, pp. 7–10, (2.2)–(2.6), fixes the orbit, parity and fast-wave convention used in the remark. Section 3, pp. 13–16, (3.5)–(3.8) and the phase after (3.8), supplies the formal amplitude and phase; the numerical prefactor is plotted in Fig. 4 (PDF p. 34).
- J. Vanneste, [*Exponential smallness of inertia-gravity-wave generation at small Rossby number*](https://webhomes.maths.ed.ac.uk/~vanneste/papers/seattlejas.pdf), Journal of the Atmospheric Sciences 65 (2008), 1622–1637; author PDF dated 2 April 2007, §3.2. Equations (3.12)–(3.17), pp. 17–19, connect the model to the oscillation estimate. The discussion on p. 20 distinguishes exact periodic solutions from slow motion, as used in the remark.
