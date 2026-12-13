# Asymptotic stability of the pre-mRNA–mRNA–protein switching PDMP

**Model.** Let $a,b>0$. A gene switches between an inactive state $\gamma=0$ and an active state $\gamma=1$; the levels $x=(x_1,x_2,x_3)\in[0,1]^3$ of pre-mRNA, mRNA and protein evolve between switches by

$$\dot x_1=\gamma-x_1,\qquad \dot x_2=a(x_1-x_2),\qquad \dot x_3=b(x_2-x_3),$$

on $[0,1]^3\times\{0,1\}$. Write $\phi_t$ for the flow of the inactive field ($\gamma=0$) and $\psi_t$ for the flow of the active field ($\gamma=1$), and $\mathbf 1=(1,1,1)$. Activation occurs at rate $q_0(x)$ and inactivation at rate $q_1(x)$, where $q_0$ and $q_1$ are continuous and strictly positive on $[0,1]^3$.

A density is a nonnegative element of $L^1$ of Lebesgue measure on $[0,1]^3$ times counting measure on $\{0,1\}$ with integral $1$. Let $\{P(t)\}_{t\ge0}$ be a strongly continuous semigroup of positive, mass-preserving operators on this $L^1$ given by the finite-jump expansion along the two flows: for every density $f$, every $t\ge0$ and every bounded continuous $h$ on $[0,1]^3\times\{0,1\}$, $\int P(t)f\,h=\int f\sum_{n\ge0}E_n(t)$, where $E_0(t)$ is the survival probability up to time $t$ along the current flow, $\exp\bigl(-\int_0^t q_\gamma\bigr)$, times $h$ at the flowed state, and $E_{n+1}(t)$ integrates over the first switch time $s\in[0,t]$ the survival probability up to $s$, times the switching rate at the flowed point, times $E_n(t-s)$ from the flowed point in the other gene state.

Let $A$ be the closure of $\{\phi_{s_1}(\mathbf 1)-\phi_{s_2}(\mathbf 1)+\phi_{s_3}(\mathbf 1):0\le s_1\le s_2\le s_3\}$. A trajectory is a pair of a continuous path $x$ on $[0,\infty)$ and a measurable switching path $\gamma$ with finitely many switches on every bounded time interval, such that $x(t)\in[0,1]^3$ and $x(t)=x(0)+\int_0^t(\text{field of }\gamma(s))(x(s))\,ds$ for all $t\ge0$.

**Theorem.** Under these assumptions:

1. There is a unique invariant density $f^*$, $\|P(t)f-f^*\|_{L^1}\to0$ for every density $f$, and the support of the measure with density $f^*$ is $A\times\{0,1\}$.
2. $A$ is compact, nonempty and contained in $[0,1]^3$. Its boundary is the union of the closure of the active trajectories $\{\psi_t(\phi_s(\mathbf 1)):s,t\ge0\}$ and the closure of the inactive trajectories $\{\phi_t(\psi_s(0)):s,t\ge0\}$.
3. $A\times\{0,1\}$ is invariant, attracts every trajectory, and is contained in every nonempty closed subset of $[0,1]^3\times\{0,1\}$ that is invariant and attracts every trajectory.
4. If $1$, $a$, $b$ are pairwise distinct, then in any eigenbasis of the inactive field ordered by the eigenvalues $-1,-a,-b$, in this order, and normalized so that $\mathbf 1$ has coordinates $(1,1,1)$,

$$A=\{(x-y+z,\ x^a-y^a+z^a,\ x^b-y^b+z^b):\ 1\ge x\ge y\ge z\ge0\},$$

and the projection of $A$ onto the coordinates with decay rates $c$ and $d$ is the region of $(u,v)$ with $0\le u\le1$ and $v$ between $u^{d/c}$ and $1-(1-u)^{d/c}$.

## Sources

- R. Rudnicki, A. Tomski, "On a stochastic gene expression with pre-mRNA, mRNA and protein contribution", arXiv:1505.06147 (2015). <https://doi.org/10.48550/arXiv.1505.06147>
