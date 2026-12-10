# Coarse stability of the macroscopic bump

This page concerns the macroscopic bump of the deterministic three-state neural automaton on a ring. It asks whether the bump, tracked by the two points where its limiting synaptic profile crosses the firing threshold, is linearly stable to small changes of its position and of its width.

**Setting.** On the ring $\mathbb S=\mathbb R/2L\mathbb Z$, where $L>0$ is the half-length of the ring, let $W$ be the periodic extension of the Mexican-hat kernel $w(x)=A_1\sqrt{B_1/L}\,e^{-4B_1x^2}-A_2\sqrt{B_2/L}\,e^{-4B_2x^2}$, where $A_1,A_2,B_1,B_2$ are positive constants; $W$ is maximal at $0$ with $W(0)>0$. Let $\kappa>0$ be the gain and $h>0$ the firing threshold. The limiting synaptic profile of a bump occupying $[\eta_1,\eta_2)$ is

$$J_b(x,\eta_1,\eta_2)=\frac{\kappa}{3}\int_{\eta_1}^{\eta_2}W(x-y)\,dy,$$

and $\Delta\in(0,L)$ is a width with $3h=\kappa\int_0^{\Delta}W(y)\,dy$, so that $J_b(0,0,\Delta)=J_b(\Delta,0,\Delta)=h$ ([Bump construction in a three-state automaton](bump-construction-in-a-three-state-automaton.md)).

**Threshold crossings.** At discrete time $t$ let $\xi(t)=(\xi_1(t),\xi_2(t))$, with $\xi_1(t)<\xi_2(t)$, be the left and right threshold crossings of the bump, that is, the endpoints of its active interval $[\xi_1(t),\xi_2(t)]$, where the profile equals $h$; $\xi_i$ with $i=1,2$ denotes either endpoint. Track the bump through the implicit map $J_b(\xi_i(t+1),\xi_1(t),\xi_2(t))=h$, $i=1,2$, whose equilibrium is $\xi_*=(0,\Delta)$. Linearizing means inserting $\xi(t)=\xi_*+\varepsilon\lambda^t v$ with small $\varepsilon$ and keeping first-order terms, which gives eigenvalues $\lambda$ with eigenvectors $v\in\mathbb R^2$.

**Proposition.** Linearizing at $\xi_*=(0,\Delta)$ gives the eigenvalues
$$\lambda_1=1\ \ (v^1=(1,1)^{\top},\ \text{translation}),\qquad \lambda_2=\frac{W(0)+W(\Delta)}{W(0)-W(\Delta)}\ \ (v^2=(-1,1)^{\top},\ \text{width}),$$
so the bump is coarsely stable to width perturbations iff $|\lambda_2|<1$, i.e. iff $W(\Delta)<0$: the bump edges must lie in the inhibitory surround of the kernel.

## Expansion

For stability, implicit differentiation of the threshold conditions gives a $2\times2$ matrix with entries $W(0)$ on the diagonal and $-W(\Delta)$ off it, scaled by $1/(W(0)-W(\Delta))$; the translation mode has eigenvalue one by rotational invariance, and the width mode contracts ($|\lambda_2| < 1$) exactly when $W(\Delta) < 0$ (monotonically without alternating sign when $-W(0) < W(\Delta) < 0$, and with alternating sign when $W(\Delta) < -W(0)$). (The source prints $\lambda_1=-1$, whose sign contradicts translation invariance, and a negative $\lambda_2$.)

## Sources

- Avitabile D, Wedgwood KCA, "Macroscopic coherent structures in a stochastic neural network: from interface dynamics to coarse-grained bifurcation analysis", J Math Biol (2017), Sect. 5.2 (bump stability analysis), <https://doi.org/10.1007/s00285-016-1070-9>, PMCID PMC5562874.
