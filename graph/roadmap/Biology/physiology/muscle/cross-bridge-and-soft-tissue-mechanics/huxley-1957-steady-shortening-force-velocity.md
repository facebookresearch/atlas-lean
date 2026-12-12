# Huxley's 1957 steady-shortening solution and force-velocity curve

In Huxley's 1957 cross-bridge model with piecewise-linear attachment and detachment rates, the steady distribution of bonds during shortening is explicit, and integrating it gives a closed-form tension that falls monotonically from the isometric value to zero at a maximal speed.

Let $n(x)$ be the fraction of cross-bridges attached at displacement $x\in\mathbb{R}$ from equilibrium, during steady shortening at speed $v>0$, so that $-v\,n'(x)=f(x)(1-n(x))-g(x)n(x)$ with $n(x)\to0$ as $x\to+\infty$. Fix $h,f_1,g_1,g_2>0$, and let $f(x)=f_1x/h$ for $0\le x\le h$ and $f(x)=0$ otherwise, $g(x)=g_1x/h$ for $x\ge0$ and $g(x)=g_2$ for $x<0$. Let each attached bridge exert force proportional to $x$, so that tension is $T(v)=c\int_{\mathbb R}x\,n(x)\,dx$ for a constant $c>0$, and put $\phi=(f_1+g_1)h/2$.

**Theorem (Huxley, 1957).** Under the hypotheses above the steady solution is $n=0$ for $x>h$, $n(x)=\frac{f_1}{f_1+g_1}\bigl(1-e^{(x^2/h^2-1)\phi/v}\bigr)$ for $0\le x\le h$, and $n(x)=n(0)e^{g_2x/v}$ for $x<0$. The tension satisfies

$$
\frac{T(v)}{T_0}=1-\frac{v}{\phi}\bigl(1-e^{-\phi/v}\bigr)\Bigl(1+\frac12\Bigl(\frac{f_1+g_1}{g_2}\Bigr)^2\frac{v}{\phi}\Bigr),\qquad T_0=\lim_{v\to0^+}T(v)=\frac{c\,f_1h^2}{2(f_1+g_1)},
$$

and $T$ is strictly decreasing on $(0,\infty)$ with a unique zero $v_{\max}>0$.

## Depends on

None.

## Proof depends on

- [Moment equations of the Huxley crossbridge model](../mathematical-biomechanics/crossbridge-kinetics/moment-equations-of-the-huxley-crossbridge-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Huxley's two-state cross-bridge transport equation in the attachment coordinate with piecewise-linear rates
2. Explicit piecewise-exponential steady solution at constant shortening velocity
3. Tension integral, its closed form and monotone decrease from the isometric value to zero at the maximal velocity

## Sources

- [A. F. Huxley, *Muscle structure and theories of contraction*, Prog. Biophys. Biophys. Chem. 7 (1957), 255-318](https://doi.org/10.1016/S0096-4174(18)30128-8)
