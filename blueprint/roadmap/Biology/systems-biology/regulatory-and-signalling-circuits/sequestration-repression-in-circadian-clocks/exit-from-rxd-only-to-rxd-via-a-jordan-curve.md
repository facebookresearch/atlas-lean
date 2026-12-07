# Exit from RXD only to RxD via a Jordan curve

This page concerns the piecewise-affine (PWA) reduction of a circadian clock with a sequestration repression motif. It asks which threshold a trajectory in region RXD can cross, using a curve that bounds trajectories in the $(x,d)$-plane.

**Model.** The skeleton clock model has activator CLOCK:BMAL1, DBP, REV-ERB and repressor PER:CRY. After nondimensionalization, $b$, $d$, $r$ and $p$ are the rescaled concentrations of CLOCK:BMAL1, DBP, REV-ERB and PER:CRY, and the difference $x=b-p$ of activator and repressor governs the dynamics. In the limit of infinitely fast sequestration the two species cannot coexist, so the free activator is $f_b(x)=\max\{x,0\}$. Replacing the decreasing Hill function of $r$ by a switch gives the piecewise-affine (PWA) system

$$\dot x=h_s(r)-\epsilon d,\qquad \dot d=f_b(x)-\beta d,\qquad \dot r=\gamma d-\delta r,\qquad h_s(r)=\mathbf 1\{r<1\},$$

with $\beta,\gamma,\delta,\epsilon>0$, where $\mathbf 1\{r<1\}$ is $1$ if $r<1$ and $0$ otherwise. Its threshold surfaces $r=1$, $x=0$ and $d=d^*=\delta/\gamma$ cut the state space into regions labeled R/r ($r>1$ or $r<1$), X/x ($x>0$ or $x<0$) and D/d ($d>d^*$ or $d<d^*$), and each region carries a linear time-invariant subsystem.

**Region RXD.** In region RXD, $\dot x=-\epsilon d$ and $\dot d=x-\beta d$. Let $H=1-\epsilon d^*$, let $\underline x=H\sqrt{d^*}$ be the lower bound for $x$ at the transition rXd$\to$rXD, and let $F=\beta\underline x/(\epsilon-\beta^2)$. The bounding Jordan curve is the curve traced from $(\underline x,d^*)$ by the comparison system $\dot x=-\epsilon x/\beta$, $\dot d=x-\beta d$ until it meets the line $x=\beta d$ at time $t_1$, and then by the system $\dot x=-\epsilon d^*$, $\dot d=x-\beta d$ until it reaches $x=0$. Let

$$x_m(t_1)=\underline x\exp\!\Big(-\frac{\epsilon}{\beta^2-\epsilon}\ln\Big(\beta\,\frac{d^*+F}{\underline x+\beta F}\Big)\Big),$$

the value of $x$ at which the trajectory of the comparison system $\dot x=-\epsilon x/\beta$, $\dot d=x-\beta d$ started at $(\underline x,d^*)$ meets the line $x=\beta d$.

**Theorem.** If
$$x_m(t_1)\Big(\frac1\beta-\frac{x_m(t_1)}{2\epsilon d^*}\Big)>d^*,$$
then the bounding Jordan curve used to track trajectories from RXD ends on $\{x=0,\ d>d^*\}$, so $d$ cannot fall below $d^*$ in RXD and the only possible exit is RXD$\to$RxD.

## Expansion

Each region's subsystem is linear, so trajectories are explicit and the times and values at region crossings can be bounded.

## Sources

- B. Böbel, M. Chaves, J.-L. Gouzé, "Circadian Clock Model with Sequestration Repression Motif: Existence of Periodic Orbits and Entrainment Properties", *Interface Focus* 15(3) (2025), 20250008, Section 3.2, Theorem 3.7, <https://doi.org/10.1098/rsfs.2025.0008> (preprint arXiv:2506.03649).
