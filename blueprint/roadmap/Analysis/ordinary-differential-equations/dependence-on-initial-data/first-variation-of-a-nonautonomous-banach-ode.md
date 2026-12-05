# The differential of a nonlinear ODE with respect to its initial data

Solve a differential equation from time $t$ to time $s$. How much does the answer change if the starting state moves by $h$? To first order there is no need to solve a second nonlinear equation: solve one **linear equation along the original trajectory** and apply its solution operator to $h$. This works in a Banach space and does not require a time derivative of the vector field.

Let $E$ be a real Banach space, $U\subset\mathbb R\times E$ open and $f:U\to E$ continuous. Assume that each state slice is Fréchet differentiable and that $(r,y)\mapsto D_x f(r,y)$ is jointly continuous into $\mathcal L(E,E)$ **in operator norm**. For $(t,x)\in U$, let $u_{t,x}$ be the maximal solution of $u'(r)=f(r,u(r))$, $u(t)=x$, on the open interval $I_{t,x}$. Write

\[
 D=\{(s,t,x):(t,x)\in U,\ s\in I_{t,x}\},\qquad R(s,t,x)=u_{t,x}(s).
\]

**First variation.** The set $D$ is open and $R:D\to E$ is jointly $C^1$. For fixed $(t,x)$, solve on $I_{t,x}$ the operator equation

\[
 Y'(r)=D_xf(r,u_{t,x}(r))\circ Y(r),\qquad Y(t)=\operatorname{id}_E.
\]

It has a unique solution there, differentiable in operator norm. Its value $Y(s)$ is $D_xR(s,t,x)$: it carries a perturbation at the **starting** state to a perturbation at the **observed** state. In particular the entire differential, on increments $(a,b,h)$ of $(s,t,x)$, is

\[
 DR(s,t,x)[a,b,h]=a\,f(s,R(s,t,x))+Y(s)\big[h-b\,f(t,x)\big].
\]

The two velocities are evaluated at different ends of the trajectory. Changing the observation time adds the terminal velocity; delaying the start subtracts the initial velocity transported to the end.

**Why the linearisation is valid.** Choose a compact interval $K\subset I_{t,x}$ containing $s,t$ in its interior, and put $u=u_{t,x}$. Its graph over $K$ is compact. Openness and continuity give a tube about that graph lying in $U$, with bounds $M$ for $\|f\|$ and $L$ for $\|D_x f\|$. Take its state sections to be balls about $u(r)$: on each one the mean inequality makes $f(r,\cdot)$ $L$-Lipschitz. No ball in $E$ needs to be compact.

A solution starting at $(\tau,z)$ near $(t,x)$ has discrepancy at time $\tau$ at most $\|z-x\|+M|\tau-t|$ from $u(\tau)$. In either time direction Grönwall multiplies that discrepancy by at most $e^{L|K|}$ while the solution stays in the tube, where $|K|$ is the length of $K$. Choose the initial discrepancy small enough to keep the solution in the inner half of the tube. It cannot stop in the interior of $K$: bounded speed gives a limit at a finite endpoint, in $U$, where local existence restarts it. Thus nearby initial data reach a common neighbourhood of $s$. This proves openness of $D$ and, by the same estimate and continuity of $u$, continuity of $R$.

Now keep $t$ fixed and set $d_h(r)=u_{t,x+h}(r)-u(r)$. Uniformly on $K$, $\|d_h(r)\|\le e^{L|K|}\|h\|$. With $A(r)=D_xf(r,u(r))$, the mean inequality along each state segment gives

\[
 \sup_{r\in K}\|f(r,u(r)+d_h(r))-f(r,u(r))-A(r)d_h(r)\|=o(\|h\|).
\]

Indeed the variation of $D_x f$ along those shrinking segments tends uniformly to zero by continuity at the compact reference graph. Hence $d_h-Yh$ starts at zero and satisfies the linear equation with a forcing of size $o(\|h\|)$. Grönwall gives $\sup_K\|d_h-Yh\|=o(\|h\|)$, which proves Fréchet, not just directional, differentiability. The derivative is jointly continuous in operator norm: in elapsed time $q=r-t$ the coefficient is $D_x f(t+q,R(t+q,t,x))$, jointly continuous on a common compact time interval and nearby data, and the linear solution operator now has the **fixed** initial time $q=0$.

Finally, uniqueness gives $R(s,t+b,x)=R(s,t,R(t,t+b,x))$ for small $b$. Integrating backwards to the old start gives $R(t,t+b,x)=x-b f(t,x)+o(|b|)$ by continuity. Applying the state differential yields the minus sign above without assuming differentiability in the starting time. The observation-time derivative is the original ODE. All three partial derivatives are continuous, hence give the displayed joint differential.

For an autonomous field $f(r,y)=X(y)$ on $\mathbb R\times V$, $R(s,t,x)=\phi_{s-t}(x)$. Comparing its two time derivatives gives $D\phi_q(x)X(x)=X(\phi_q(x))$ whenever $q\in I_{0,x}$. Neither this identity nor first variation asserts that a trajectory exists for all time.

## Depends on

- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [The linear solution operator](linear-solution-operator.md)

## Proof depends on

- [Convergence of Picard iterates for a globally state-Lipschitz field](../picard-iteration/picard-iterates-converge.md)
- [Grönwall’s integral inequality](../gronwall-inequality/gronwall-inequality-integral-form.md)
- [Maximal solutions for locally state-Lipschitz equations](../maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)
- [Existence and uniqueness for a continuous linear equation in a Banach space](../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Joint operator-norm continuity on a compact time interval](continuous-on-linear-solution-operator.md)
- [Identity at the initial time](linear-solution-operator-self.md)
- [The operator differential equation](has-deriv-at-linear-solution-operator.md)

## Sources

- F. Paulin, *Topologie, analyse et calcul différentiel*, [§7.5, Thm 7.21(3), first-order case](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=257), pp. 255–258, 265–266; [Lemma 7.29](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=268), pp. 268–270; [§7.6, Thm 7.30(3)](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=273), pp. 273–274.
- The Tau Ceti contributors prove the [nonlinear Banach first variation](https://github.com/TauCetiProject/TauCeti/blob/0c703d54281890e99b303ac2f25914c965a19b0a/TauCeti/Analysis/ODE/VariationalEquation.lean#L53-L89) and [the initial-time derivative and joint C¹ regularity](https://github.com/TauCetiProject/TauCeti/blob/0c703d54281890e99b303ac2f25914c965a19b0a/TauCeti/Analysis/ODE/VariationalEquation.lean#L218-L244) for a field on all of ℝ × E with one global state-Lipschitz constant valid at every time. They assume time continuity and a jointly operator-norm continuous state derivative, not time differentiability. Paulin’s additional step here is to follow nearby starts along a compact segment of a maximal trajectory in an arbitrary open domain, without extending the field to all states.
- [Local Picard–Lindelöf solution boxes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/ExistUnique.lean#L76-L124) and [the estimate for approximate trajectories](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/Gronwall.lean#L162-L173).
- [Continuous dependence of the linear solution operator](https://github.com/facebookresearch/atlas-lean/blob/d04079381af08ee281ce64f7288b6bea49b4ca58/MathlibExt/Analysis/ODE/VariationalEquation.lean#L522-L528) and [its operator differential equation](https://github.com/facebookresearch/atlas-lean/blob/d04079381af08ee281ce64f7288b6bea49b4ca58/MathlibExt/Analysis/ODE/VariationalEquation.lean#L622-L625). These give linear transport, not the identification with the nonlinear differential. The [finite-dimensional autonomous identification](https://github.com/facebookresearch/atlas-lean/blob/d04079381af08ee281ce64f7288b6bea49b4ca58/MathlibExt/Analysis/ODE/SmoothDependence.lean#L132-L147) is a special case. Both modules acknowledge Tsutomu Okano (toskua).
- [Differentiability in the initial point](has-fderiv-at-solutions-initial.md) is the registered finite-dimensional autonomous theorem, not a proof of the Banach extension above.
