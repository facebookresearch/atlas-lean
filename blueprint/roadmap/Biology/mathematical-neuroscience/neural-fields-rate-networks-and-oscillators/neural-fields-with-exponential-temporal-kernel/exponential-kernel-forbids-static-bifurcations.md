# Exponential kernel forbids static bifurcations

This page concerns a neural field on the real line with an exponential temporal kernel, a leak term and a finite transmission speed. It asks whether the spatially uniform equilibrium of this field can change stability through a static bifurcation, one that leads to temporally constant solutions.

**Model.** On $\Omega=\mathbb R$, the membrane activity $v(x,t)$ at position $x$ and time $t$ satisfies

$$v(x,t)=\int_{-\infty}^t\kappa(t-s)S(x,s)\,ds+\int_{-\infty}^t\Big(-\frac{v(x,s)}{\tau}+I_1(x,s)\Big)ds,\qquad S(x,t)=c\int_\Omega J(y-x)\,F\Big(v\big(y,t-\tfrac{|y-x|}{\nu}\big)\Big)dy+I_2(x,t),$$

with exponential temporal kernel $\kappa(u)=\alpha e^{-\alpha u}$ for $u\ge0$ (and $0$ for $u<0$; normalized, $\alpha>0$), leak time constant $\tau>0$, transmission speed $\nu>0$, even connectivity kernel $J$, smooth transfer function $F$ with derivative $F'$, coupling $c>0$, and inputs $I_1,I_2$ (the external and the internal input currents). For constant inputs $I_1\equiv E$, $I_2\equiv I_0$ the spatially uniform equilibrium is $v_0=\tau E$.

**Linearization.** Perturbations $w=v-v_0$ of the form $w=e^{\lambda t}e^{ikx}$, with growth rate $\lambda\in\mathbb C$, wave number $k\in\mathbb R$ and $i$ the imaginary unit, satisfy the dispersion relation

$$\tau\lambda+1=\beta\,\frac{\lambda}{\alpha+\lambda}\int_{-\infty}^{\infty}J(z)\,e^{-\lambda|z|/\nu}e^{-ikz}\,dz,\qquad \beta=\alpha c\tau F'(v_0).$$

A static bifurcation, one that leads to temporally constant solutions, requires a root $\lambda=0$ of this relation.

**Theorem.** The model admits no static bifurcation (saddle-node, pitchfork, or static Turing) from the uniform equilibrium $v_0$: $\lambda=0$ never solves the dispersion relation.

## Expansion

At $\lambda=0$ the right-hand side vanishes because of the factor $\lambda/(\alpha+\lambda)$, while the left-hand side equals $1$; this factor is the trace of the derivative of the exponential kernel, so the field responds to changes of input rather than to constant levels.

## Sources

- E. Shamsara, M. E. Yamakou, F. M. Atay, J. Jost, "Dynamics of neural fields with exponential temporal kernel", *Theory in Biosciences* 143(2):107–122 (2024), Theorem 1 (Section 3), <https://doi.org/10.1007/s12064-024-00414-7>, PMCID: PMC11127868.
