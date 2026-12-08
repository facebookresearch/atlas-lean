# Bump construction in a three-state automaton

This page concerns the deterministic limit of a three-state neural network posed on a ring. It asks what limiting synaptic profile a finely striped state of refractory, quiescent and spiking neurons produces, and which width makes an interval reproduce itself as its own active set.

**Model.** On the ring $\mathbb S=\mathbb R/2L\mathbb Z$, where $L>0$ is the half-length of the ring, each neuron $x\in\mathbb S$ is, at discrete time $t$, refractory ($u=-1$), quiescent ($u=0$) or spiking ($u=1$), where $u(x,t)$ denotes the state of neuron $x$ at time $t$. For $k\in\{-1,0,1\}$ let $X_k(t)=\{x:u(x,t)=k\}$. With a Mexican-hat kernel $w(x)=A_1\sqrt{B_1/L}\,e^{-4B_1x^2}-A_2\sqrt{B_2/L}\,e^{-4B_2x^2}$, where $A_1,A_2,B_1,B_2$ are positive constants, its periodic extension $W$ (maximal at $0$ with $W(0)>0$), and gain $\kappa>0$, the synaptic input is

$$J(x,t)=\kappa\int_{X_1(t)}W(x-y)\,dy .$$

In the deterministic limit (Heaviside firing with threshold $h>0$ and certain recovery) the update is: spiking neurons become refractory, refractory neurons become quiescent, and a quiescent neuron spikes iff $J(x,t)\ge h$:

$$X_{-1}(t+1)=X_1(t),\quad X_0(t+1)=X_{-1}(t)\cup\big(X_0(t)\cap X_<(t)\big),\quad X_1(t+1)=X_0(t)\cap X_\ge(t),$$

where $X_\ge(t)=\{x:J(x,t)\ge h\}$ is the active set and $X_<(t)$ is its complement.

**Striped states.** Fix points $\eta_1<\eta_2$ of the ring and an integer $m\ge1$. Let $\delta=(\eta_2-\eta_1)/(3m)$ and split $[\eta_1,\eta_2)$ into the $3m$ equal strips $S_j=[\eta_1+(j-1)\delta,\ \eta_1+j\delta)$, $j=1,\dots,3m$. Let the states $-1,0,1$ occupy the strips cyclically: the spiking set is $X_{1,m}=\bigcup_{j=1}^{m}S_{3j}$, the strips $S_{3j-2}$ and $S_{3j-1}$ ($j=1,\dots,m$) carry the other two states, and the rest of the ring is quiescent.

**Proposition.** The mesoscopic profiles $J_m(x)=\kappa\int_{X_{1,m}}W(x-y)\,dy$ converge, as $m\to\infty$, uniformly in $x$ to
$$J_b(x,\eta_1,\eta_2)=\frac{\kappa}{3}\int_{\eta_1}^{\eta_2}W(x-y)\,dy,$$
and if $\Delta\in(0,L)$ satisfies
$$3h=\kappa\int_0^{\Delta}W(y)\,dy,$$
then $J_b(0,0,\Delta)=J_b(\Delta,0,\Delta)=h$: the interval $[0,\Delta]$ is reproduced as its own active set, a macroscopic bump of width $\Delta$.

## Expansion

Within a fully resolved bump every neuron cycles $0\to1\to-1\to0$, so at any time a third of the active region spikes. As $m\to\infty$ the spiking strips equidistribute in $[\eta_1,\eta_2)$, and the Riemann sums $\kappa\sum_j\int_{S_{3j}}W(x-y)\,dy$ converge uniformly to one third of the full integral by uniform continuity of $W$; this is the factor $1/3$ in $J_b$. The threshold condition makes the endpoints of $[0,\Delta]$ exactly critical, and by symmetry of $W$ the input exceeds $h$ inside.

## Sources

- Avitabile D, Wedgwood KCA, "Macroscopic coherent structures in a stochastic neural network: from interface dynamics to coarse-grained bifurcation analysis", J Math Biol (2017), Proposition 1 (Sect. 5.1, Bump construction), <https://doi.org/10.1007/s00285-016-1070-9>, PMCID PMC5562874.
