# Periodic orbit of the PWA sequestration clock

This page concerns the piecewise-affine (PWA) reduction of a circadian clock with a sequestration repression motif. It asks which sequence of regions its trajectories can follow and whether the system has a periodic orbit.

**Model.** The skeleton clock model has activator CLOCK:BMAL1, DBP, REV-ERB and repressor PER:CRY. After nondimensionalization, $b$, $d$, $r$ and $p$ are the rescaled concentrations of CLOCK:BMAL1, DBP, REV-ERB and PER:CRY, and the difference $x=b-p$ of activator and repressor governs the dynamics. In the limit of infinitely fast sequestration the two species cannot coexist, so the free activator is $f_b(x)=\max\{x,0\}$. Replacing the decreasing Hill function of $r$ by a switch gives the piecewise-affine (PWA) system

$$\dot x=h_s(r)-\epsilon d,\qquad \dot d=f_b(x)-\beta d,\qquad \dot r=\gamma d-\delta r,\qquad h_s(r)=\mathbf 1\{r<1\},$$

with $\beta,\gamma,\delta,\epsilon>0$, where $\mathbf 1\{r<1\}$ is $1$ if $r<1$ and $0$ otherwise. Its threshold surfaces $r=1$, $x=0$ and $d=d^*=\delta/\gamma$ cut the state space into regions labeled R/r ($r>1$ or $r<1$), X/x ($x>0$ or $x<0$) and D/d ($d>d^*$ or $d<d^*$), and each region carries a linear time-invariant subsystem.

**Assumption 3.1.** $\gamma>\epsilon\delta$, equivalently $\epsilon d^*<1$; then $d<d^*$ implies $\dot x>0$. Under this assumption the transitions RxD$\to$Rxd$\to$rxd$\to$rXd$\to$rXD are forced.

**Conditions.** Let $H=1-\epsilon d^*$, let $\underline x=H\sqrt{d^*}$ and $\overline x=\big(\sqrt{\beta^2d^{*2}+2Hd^*}-\beta d^*\big)/H$ be the lower and upper bounds for $x$ at the transition rXd$\to$rXD, and let $G=\overline x-\beta d^*$ and $F=\beta\underline x/(\epsilon-\beta^2)$. Let

$$x_m(t_1)=\underline x\exp\!\Big(-\frac{\epsilon}{\beta^2-\epsilon}\ln\Big(\beta\,\frac{d^*+F}{\underline x+\beta F}\Big)\Big),$$

the value of $x$ at which the trajectory of the comparison system $\dot x=-\epsilon x/\beta$, $\dot d=x-\beta d$ started at $(\underline x,d^*)$ meets the line $x=\beta d$. The hypothesis of Theorem 3.5 is condition (C1), and the hypothesis of Theorem 3.7 is condition (C2):

$$\text{(C1)}\quad \sqrt{\frac{2}{\gamma(\underline x-\beta/\epsilon)}}<\frac{\sqrt{G^2+2H^2/\epsilon}-G}{H},\qquad \text{(C2)}\quad x_m(t_1)\Big(\frac1\beta-\frac{x_m(t_1)}{2\epsilon d^*}\Big)>d^*.$$

The return map is the first-return map of the flow to a section of the surface $x=0$ where trajectories pass from RXD to RxD.

**Theorem.** Under Assumption 3.1 and the hypotheses (C1) and (C2) of Theorems 3.5 and 3.7, the only possible itinerary is the cycle RxD$\to$Rxd$\to$rxd$\to$rXd$\to$rXD$\to$RXD$\to$RxD; if all solutions stay bounded, the return map on a section of the transition RXD$\to$RxD has a fixed point and the PWA system has a periodic orbit.

## Expansion

Each region's subsystem is linear, so trajectories are explicit and the times and values at region crossings can be bounded (Lemmas 7.1–7.2 bound $x$ after stage rXd). Excluding every alternative exit from each region leaves a single cyclic itinerary. A compact convex subset of the section through the transition RXD$\to$RxD, avoiding the equilibrium, is then mapped into itself by the first-return map, and Brouwer's fixed-point theorem gives a periodic orbit. The sequestration loop acts like a Goodwin oscillator in which degradation of the activator is replaced by stoichiometric titration against its repressor.

## Sources

- B. Böbel, M. Chaves, J.-L. Gouzé, "Circadian Clock Model with Sequestration Repression Motif: Existence of Periodic Orbits and Entrainment Properties", *Interface Focus* 15(3) (2025), 20250008, Section 3.2, Corollary 3.8, <https://doi.org/10.1098/rsfs.2025.0008> (preprint arXiv:2506.03649).
