# Spiking zone invariance and voltage-parametrised blow-up in nonlinear adaptive integrate-and-fire neurons

**Model.** The nonlinear bidimensional integrate-and-fire neuron (adaptive exponential, quartic and related models) has membrane potential $v$ and adaptation variable $w$ with

$$\dot v = F(v) - w + I(t), \qquad \dot w = a(bv - w), \qquad a, b \ge 0,$$

where $F$ is $C^3$, strictly convex, $\lim_{x\to-\infty}F'(x) \le 0$, and $F(v) \ge \alpha v^{1+\varepsilon}$ for large $v$ (some $\alpha, \varepsilon > 0$). A spike is the finite-time blow-up of $v$ (or crossing of a cutoff $\theta$), after which $(v,w) \mapsto (v_r, w + d)$. If moreover $F(v) \ge \alpha v^{2+\varepsilon}$, $w$ stays bounded at the blow-up time, so the reset value $w + d$ is well defined.

**Definition.** Given a lower input bound $I^*$, let $v_+(I^*,b)$ be the largest real root of $F(v)-bv+I^*=0$, or $-\infty$ if there is no root. The spiking zone used below is $Z^*=Z(I^*,b)=\{(v,w):v>v_+(I^*,b),\ w\le bv\}$. The lower voltage bound is strict: if $v_+$ is finite, $(v_+,bv_+)$ is an equilibrium when $I\equiv I^*$.

**Theorem.** Assume $I(t) \ge I^*$ on $(\tau_0, \tau_1)$.
1. $Z^*$ is positively invariant under the flow.
2. For $(v_0, w_0) \in Z^*$ the solution has $\dot v > 0$, so $t \mapsto v(t)$ is smoothly invertible; its inverse $T(v)$ and $W(v) = w(T(v))$ solve

$$\frac{dT}{dv} = \frac{1}{F(v) - W + I(T)}, \qquad \frac{dW}{dv} = \frac{a(bv - W)}{F(v) - W + I(T)},$$

and the spike (explosion) time and the adaptation value at the spike are $\lim_{v\to\infty}T(v)$ and $\lim_{v\to\infty}W(v)$. If moreover $I(t)\ge I^*$ for all $t\ge\tau_0$, the first limit is finite; the second is finite when $F(v)\ge\alpha v^{2+\varepsilon}$, but may be $+\infty$ otherwise (for $F(v)=v^2$ with $a,b>0$ the adaptation variable diverges at the spike).
3. *Explicit Euler.* Start at time $t_0$ with $(v_0, w_0) \in Z^*$ and step $\tau > 0$ satisfying $\tau a < 1$. Assume $I(t_0 + n\tau) \ge I^*$ for every integer $n \ge 0$. Without a cutoff or reset, the iterates stay in $Z^*$: $(v_n)$ is strictly increasing and tends to $+\infty$, though each iterate is finite. The sequence $(w_n)$ is nondecreasing. It increases at step $n$ if $a > 0$ and $w_n < bv_n$; if $b > 0$, this strict inequality holds from $n = 1$ on.

## Proof sketch

On the boundary $w=bv$ with $v>v_+$, $\frac{d}{dt}(w-bv)=-b(F(v)-bv+I(t))\le 0$, strictly if $b>0$. When $b=0$, $\dot w=-aw$ preserves $w\le 0$. While $w\le bv$ and $v>v_+$, $\dot v\ge F(v)-bv+I^*>0$, so the trajectory cannot cross back below the voltage bound. Using $v$ as the independent variable removes the singularity. In $Z^*$, $W\le bv$ and $W$ is nondecreasing in $v$, so $0<dT/dv\le 1/(F(v)-bv+I^*)$, which is integrable at $\infty$ when $F(v)\ge\alpha v^{1+\varepsilon}$; hence $\lim_{v\to\infty}T(v)$ is finite. Similarly, since $W\ge w_0$, $0\le dW/dv\le a(bv-w_0)/(F(v)-bv+I^*)$, which is integrable when $F(v)\ge\alpha v^{2+\varepsilon}$; then $\lim_{v\to\infty}W(v)$ is finite too. Under $F(v)\ge\alpha v^{1+\varepsilon}$ alone this fails: for $F(v)=v^2$, $a,b>0$ and bounded input, the same bound gives $W(v)=O(\log v)$, so $bv-W\ge bv/2$ for large $v$ and $dW/dv\ge ab/(4v)$, whence $W(v)\to\infty$; Touboul notes in Section 1 that the adaptation variable diverges at a spike in the quadratic model, which does not satisfy (A2). Where the limits are finite they are computable to fixed precision by integrating in $v$. This yields a hybrid algorithm: a time-stepped Euler scheme away from the $v$-nullcline, switched to integration in $v$ inside the spiking zone, with step sizes chosen to guarantee a prescribed error on $w$ at the cutoff.

## Sources

- Jonathan Touboul, "On the Simulation of Nonlinear Bidimensional Spiking Neuron Models", *Neural Computation* 23 (2011), 1704–1742, <https://doi.org/10.1162/neco_a_00141>. [arXiv:1008.1954v2](https://arxiv.org/abs/1008.1954v2), Section 1 (assumptions (A1) and (A2), and the quadratic model), Section 2.1 (Definition 1 and Lemma 1), and Section 3 (Theorem 2, proved as Theorem 5 in Appendix A).
