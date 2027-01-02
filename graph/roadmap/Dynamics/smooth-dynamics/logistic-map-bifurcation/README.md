# Nonlinear dynamics and chaos: from equilibria to the logistic map

A fixed point starts to repel. Where do the orbits go? For one parameter the logistic map sends nearby states towards a pair that alternate forever. For another parameter the same family carries the dynamics of a doubling angle. Telling those answers apart takes more than a picture of a trajectory.

**Prerequisites.** Use derivatives and the mean value theorem, eigenvalues of a real matrix, and existence and uniqueness for ordinary differential equations. For the last step, know what an open interval and a dense subset are; read angles modulo one turn. No probability or numerical-analysis course is needed.

## 1. Choose the clock before drawing the portrait

An autonomous ODE $\dot z=F(z)$ assigns a velocity to a state, independent of the time on the clock. For a $C^1$ vector field on an open subset of Euclidean space there is a unique local solution through each point. Write $\Phi_t(z)$ for its value at time $t$. Then $\Phi_0(z)=z$ and $\Phi_{s+t}(z)=\Phi_s(\Phi_t(z))$ wherever the trajectories are defined. Calling this a flow for **all** real times requires solutions for all real times. A self-map $f:X\to X$ instead gives a rule for the *next state*: after $n$ steps the state is $f^n(x)$. Sampling a flow at a fixed positive time gives a map wherever that time step exists; an arbitrary self-map need not come from such sampling.

An equilibrium has $F(p)=0$; a fixed point has $f(p)=p$. A phase portrait draws trajectories in **state space** and puts arrows on them for increasing time. For the planar system $\dot u=-u,\ \dot v=v$, the solutions are $(u_0e^{-t},v_0e^t)$. Draw the two invariant axes first: arrows point in on the horizontal axis and out on the vertical one. Off the axes the product $uv$ is constant. The origin is a saddle: attraction along one line is not stability against all small perturbations. Compare Orloff, [Topic 27, “Qualitative behavior of linear systems”](https://ocw.mit.edu/courses/es-1803-differential-equations-spring-2024/mites_1803_s24_topic27.pdf), on constructing phase portraits from eigendirections.

## 2. Ask whether nearby means nearby forever

An equilibrium is Lyapunov stable (see the [scalar definition](../stability-of-equilibria/is-lyapunov-stable.md)) if, for each tolerance $\varepsilon>0$, all starts sufficiently close stay within $\varepsilon$ at **all** forward times. It is locally asymptotically stable if it is stable and all sufficiently near starts also converge to it. For maps, replace continuous time by integer iterates. A stable equilibrium need not attract: in $\dot u=-v,\ \dot v=u$, distance from the origin stays constant on every orbit.

Linearize an ODE at an equilibrium by $\dot h=DF(p)h$. Negative real parts of all eigenvalues give local decay; the [conditional decay theorem](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md) bounds trajectories **already defined for all forward time**. It is not itself an existence theorem. For a scalar map the linearization is instead $h_{n+1}=f'(p)h_n$: compare the multiplier's **modulus with one**, not its real part with zero. In both settings borderline linearizations can miss the answer: $\dot u=-u^3$ and $\dot u=u^3$ both have derivative zero at the origin, but the arrows point in for one and out for the other. See Rothman, [Lectures 2–3, §§1.1–1.2](https://ocw.mit.edu/courses/12-006j-nonlinear-dynamics-chaos-fall-2022/mit12_006jf22_lec2-3.pdf), and the [scalar sign criterion](../stability-of-equilibria/is-lyapunov-stable-of-pos-of-neg.md).

**A parameter can change the portrait.** In the saddle-node normal form $\dot u=\mu-u^2$, negative $\mu$ gives no equilibria. At zero the origin attracts from the right but repels from the left. For $\mu>0$, the negative root repels and the positive root attracts. Sketch arrows in each of the three cases (Rothman, §2.1.1). This is a change in the number of equilibria. The map below undergoes a different bifurcation: an existing fixed point persists while an attracting two-cycle is born.

## 3. Capstone: what follows the first flip?

Let $x_{n+1}=f_r(x_n)=rx_n(1-x_n)$ with $0\le x_0\le1$ and $0\le r\le4$. Since $0\le x(1-x)\le1/4$, every iterate stays in the interval. Factor the fixed-point equation as $x(r-1-rx)=0$. Zero is fixed; the distinct positive branch exists exactly for $r>1$ and is $p_r=1-1/r$. Substitution into $f_r'(x)=r(1-2x)$ gives $f_r'(p_r)=2-r$.

- [Logistic Map](logistic-map.md)
- [Fixed points and multipliers of the logistic map](fixed-points.md)
- [Geometric decay of logistic iterates below parameter one](geometric-decay-below-one.md)
- [One-step error at the positive logistic fixed point](one-step-error-at-the-positive-fixed-point.md)
- [Two-step error at the positive logistic fixed point](two-step-error-at-the-positive-fixed-point.md)
- [Convergence of logistic iterates with one-step ratios in $(-1,1)$](convergence-from-one-step-ratios.md)
- [Points in $[2/r,1]$ are mapped at or below the positive fixed point](upper-interval-maps-below-fixed-point.md)
- [Orbits below the positive fixed point reach $[1/r,p]$](lower-orbits-reach-reciprocal-interval.md)
- [Convergence of logistic iterates starting in $(1/r,p)$](convergence-from-reciprocal-interval.md)
- [Limits of logistic iterates for $1<r\le 3$](limits-above-one-through-three.md)

**At $r=2.8=14/5$**, $p_r=9/14$ and its multiplier is $-4/5$. Sufficiently near iterates alternate sides and converge (unless they land on the point). In a cobweb diagram, move vertically from $y=x$ to $y=f_r(x)$, then horizontally back to $y=x$. The cobweb suggests the alternating approach; the slope bound proves local convergence.

**At $r=3.2=16/5$**, $p_r=11/16$ still exists, now with multiplier $-6/5$. Find what *does* attract: remove the fixed-point factor from $f_r^2(x)-x$. The remaining quadratic is $r^2x^2-r(r+1)x+(r+1)$. At $r=16/5$ its roots are $(21-\sqrt{21})/32$ and $(21+\sqrt{21})/32$. Neither is fixed; each maps to the other. The product of their one-step slopes is $4+2r-r^2=4/25$. Thus the **second** iterate contracts locally about each member of the pair, even though the original fixed point repels. Starting exactly at $11/16$ still gives a constant orbit.

- [The first period doubling of the logistic map](first-period-doubling.md)
- [Feigenbaum renormalization](feigenbaum-renormalization/README.md)

**Diagnostic.** Iterate from $x_0=0.4$ and plot the last 20 of 80 steps at each parameter. Label the axes and the transient you discarded. A bifurcation diagram stacks such sampled values against the parameter; unlike a phase portrait it does not keep the arrows or time order. Neither a finite cloud nor a few separating trajectories proves a limit, dense periodic points or chaos. Indeed $f_{3.2}([0,1])\subset[0,0.8]$: starts in $(0.1,0.2)$ can never reach $(0.9,1)$. The map is not even transitive on **the whole interval**. This is a mathematical obstruction, not a resolution issue in the plot.

## 4. Capstone at four: prove chaos on a specified space

Use **Devaney chaos** for a continuous self-map $f$ of a metric space $X$. It requires all three properties: (i) for every pair of nonempty open sets $U,V$, some $n\ge0$ satisfies $f^n(U)\cap V\ne\varnothing$; (ii) periodic points are dense in $X$; (iii) some $\delta>0$ works for *every* $x$ and *every* neighborhood of $x$: some $y$ in that neighborhood and some $n\ge0$ have $d(f^n x,f^n y)>\delta$. Here $X=[0,1]$ has its usual metric and relative topology. A single large separation after a selected number of steps does not establish those quantifiers. For the open-set and metric formulations, see Foucart, [“On definitions of discrete topological chaos,” §1 and Definition 2.1, pp. 1–2](https://foucart.github.io/publi/chaos.pdf). Dummit, [*Dynamics, Chaos, and Fractals*, §3.2.2, pp. 18–19](https://dummit.cos.northeastern.edu/teaching_sp25_3543/dynamics_3_chaotic_dynamics_v2.50.pdf#page=18), states the three-part definition and illustrates it using the half-open interval representative of doubling. Below we use the circle, where doubling is continuous.

Now set $r=4$, independently of the calculation at the first flip. On the circle $\mathbb R/\mathbb Z$ take $D(\theta)=2\theta\pmod1$ and $h(\theta)=\sin^2(\pi\theta)$. The function $h$ is continuous, well defined modulo one, and onto $[0,1]$. The double-angle identity gives

$$
f_4(h(\theta))=4\sin^2(\pi\theta)\cos^2(\pi\theta)=\sin^2(2\pi\theta)=h(D\theta).
$$

Iterating gives $f_4^n(h(\theta))=h(2^n\theta)$. This is a **semiconjugacy from doubling to the logistic map**, not a conjugacy: $h(\theta)=h(-\theta)$. Interior values have two preimages; zero and one have one each on the circle. Compare the [full tent and quadratic at four](../../low-dimensional-dynamics/finite-branch-interval-models/tent-and-quadratic-at-four.md): its $H(t)=\sin^2(\pi t/2)$ on the **interval** is injective and conjugates the tent map, not circle doubling. See also Weisstein, [“Logistic Map, $r=4$,” equations (4), (7)–(18)](https://mathworld.wolfram.com/LogisticMapR=4.html). In the [interval representative for doubling](../../low-dimensional-dynamics/ulam-method-and-doubling-map/maps-to-doubling-map.md), identify the endpoints to recover the circle; continuity here refers to the circle topology.

1. **Open sets spread.** If $U\subset[0,1]$ is nonempty and relatively open, $h^{-1}(U)$ contains an open arc of positive length. Some power of two times its length is strictly greater than one full turn. Its image under that power of $D$ covers the circle, so $f_4^n(U)=[0,1]$. In particular it meets any nonempty open $V$.
2. **Periodic points recur densely.** Angles $k/(2^m-1)$ for $m\ge1$ return after $m$ doublings, not necessarily for the first time. Their mesh tends to zero. Every $h^{-1}(U)$ therefore contains one, and its image is a periodic point of $f_4$ in $U$.
3. **Sensitivity follows here directly.** Given $x$ and a neighborhood, take a relatively open $U$ containing $x$ inside it. At the covering time from step 1, one of $0$ and $1$ is at least $1/2$ from $f_4^n(x)$. Some $y\in U$ maps to that endpoint. Thus one constant, for example $\delta=1/3$, works for all $x$ and all neighborhoods. There is no need to assume that an arbitrary semiconjugacy preserves sensitivity.

**Exceptions are part of the example.** The angles $1/3$ and $2/3$ form a doubling two-cycle, yet both project to the *fixed* point $3/4$. A dyadic angle eventually doubles to zero; for instance $1/4$ projects to the orbit $1/2\mapsto1\mapsto0\mapsto0$. In binary digits doubling acts as the [one-sided shift](../../ergodic-theory/mixing/shift.md); use the terminating expansion for dyadics, which have two names. Rational angles have finite orbits because only finitely many residues occur at a fixed denominator, hence are [eventually periodic](../../topological-symbolic-dynamics/eventually-periodic-sequences/of-finite-orbit.md). Chaos is a property of this map on this space, **not** the assertion that every orbit is irregular or dense.

**Hand in:** the two multipliers at the positive fixed point, the two-step multiplier of the alternating pair, the commuting identity at four, and one exceptional orbit. Mark which conclusions come from algebra and which ones your plot merely illustrates. These are claims about deterministic maps, not evidence that a measured population follows the recurrence.

## Period three in the logistic family

- [An explicit logistic three-cycle at four](an-explicit-logistic-three-cycle-at-four.md)
- [First three-cycle of the logistic family](first-three-cycle-of-the-logistic-family.md)
- [All least periods from the logistic three-cycle threshold](all-least-periods-above-the-logistic-threshold.md)
- [No logistic three-cycle through parameter three](no-logistic-three-cycle-through-parameter-three.md)
