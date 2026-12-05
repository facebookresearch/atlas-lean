# Fluid AIMD/TCP Reno equilibrium square-root law and implicit utility

In Kelly's continuous-time fluid model of TCP Reno congestion avoidance (additive increase by $1$ packet per RTT, multiplicative halving on loss), equilibrium throughput scales inversely with round-trip time and the square root of packet loss probability, corresponding to an explicit strictly concave utility function.

Consider a fluid TCP Reno source $r$ with constant round-trip time $R_r > 0$, congestion window $W_r(t) > 0$, sending rate $x_r(t) = W_r(t) / R_r$, and packet loss probability $q_r \in (0, 1)$. Under additive increase of $1$ packet per RTT on non-lost packets and multiplicative decrease by factor $1/2$ upon each loss event arriving at rate $x_r(t) q_r$, Kelly's fluid AIMD differential equation (Kelly 2001, Section 4, Equation (10) with $m_r = 1$) is

$$
\frac{d x_r}{dt} = \frac{1 - q_r}{R_r^2} - \frac{1}{2} x_r(t)^2 q_r
$$

(with small-loss approximation $\dot{x}_r = \frac{1}{R_r^2} - \frac{1}{2} x_r(t)^2 q_r$).

**Theorem (TCP Fluid Equilibrium and Utility Characterization — Kelly 2001, Section 4, Equations (13)–(15) and Theorem 3).**

**1. Square-root equilibrium law.** For any constant loss probability $q_r \in (0, 1)$, the unique positive equilibrium rate of the small-loss fluid equation $\dot{x}_r = \frac{1}{R_r^2} - \frac{1}{2} x_r^2 q_r$ is

$$
x_r^* = \frac{\sqrt{2}}{R_r \sqrt{q_r}},
$$

and for the exact $(1 - q_r)$ fluid equation it is $x_r^* = \frac{\sqrt{2(1 - q_r)}}{R_r \sqrt{q_r}}$. (In Padhye et al.'s stochastic renewal model with $b$ packets per ACK and loss probability $q_r \to 0^+$, Section 2.1 Equation (17) yields leading-order throughput $\frac{\sqrt{3/(2b)}}{R_r \sqrt{q_r}} + o(1/\sqrt{q_r})$.)

**2. Implicit NUM utility.** Identifying equilibrium loss $q_r$ with marginal utility $U_r'(x_r^*)$, Kelly's exact fluid TCP Reno dynamics correspond to the strictly concave, increasing utility function

$$
U_r(x_r) = \frac{\sqrt{2}}{R_r} \arctan\!\left(\frac{R_r x_r}{\sqrt{2}}\right)
$$

(and the small-loss form corresponds to $U_r(x_r) = -\frac{2}{R_r^2 x_r}$; Low's Table I uses decrease coefficient $2/3$, yielding $(\sqrt{3/2}/R_r)\arctan(\sqrt{2/3}\, R_r x_r)$), exhibiting inverse-RTT bias relative to proportional fairness ($U_r(x_r) = \log x_r$).

## Proof sketch

Setting $\dot{x}_r = 0$ in $\frac{1}{R_r^2} - \frac{1}{2} x_r^2 q_r = 0$ gives $x_r^* = \sqrt{2}/(R_r\sqrt{q_r})$, and solving for $q_r$ gives

$$
q_r = \frac{2}{R_r^2 (x_r^*)^2} = \frac{d}{dx_r}\!\left(-\frac{2}{R_r^2 x_r}\right),
$$

whose second derivative $-4 / (R_r^2 x_r^3) < 0$ confirms strict concavity on $(0, \infty)$. For the exact $(1 - q_r)$ form, setting $\dot{x}_r = 0$ yields $q_r (1 + \frac{1}{2} R_r^2 x_r^2) = 1$, hence

$$
q_r = \frac{1}{1 + \frac{1}{2} R_r^2 x_r^2} = \frac{d}{dx_r}\!\left(\frac{\sqrt{2}}{R_r}\arctan\!\left(\frac{R_r x_r}{\sqrt{2}}\right)\right),
$$

whose derivative in $x_r$ is strictly negative on $(0, \infty)$, confirming strict concavity.

## Depends on

- [Kelly network utility maximization primal and dual decomposition](network-utility-maximization-primal-and-dual.md)

## Proof depends on

- [Kelly network utility maximization primal and dual decomposition](network-utility-maximization-primal-and-dual.md)

## Sources

- F. P. Kelly, "Mathematical Modelling of the Internet", in *Mathematics Unlimited — 2001 and Beyond*, Springer, 2001, pp. 685–702, [doi:10.1007/978-3-642-56478-9_35](https://doi.org/10.1007/978-3-642-56478-9_35), Section 4, Equations (10) and (13)–(15), Theorem 3.
- S. H. Low, "A Duality Model of TCP and Queue Management Algorithms", *IEEE/ACM Transactions on Networking* 11(4):525–536, 2003, [doi:10.1109/TNET.2003.815297](https://doi.org/10.1109/TNET.2003.815297), Section III, Table I.
- J. Padhye, V. Firoiu, D. Towsley and J. Kurose, "Modeling TCP Throughput: A Simple Model and Its Empirical Validation", *Proceedings of ACM SIGCOMM '98*, 1998, pp. 303–314, [doi:10.1145/285237.285291](https://doi.org/10.1145/285237.285291), Section 2.1.
