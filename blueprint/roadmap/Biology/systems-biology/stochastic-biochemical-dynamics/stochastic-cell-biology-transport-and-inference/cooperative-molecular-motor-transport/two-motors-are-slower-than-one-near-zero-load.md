# Two motors are slower than one near zero load

This page compares the long-run speed of a cargo towed along a microtubule by two identical processive motors with its speed when one motor tows it. The load is a small constant external force, and the model is simplified: the cargo always sits at the mean position that the motors set.

**Model.** A cargo is towed along a microtubule by processive motors (kinesin or dynein), each tethered to the cargo by a linear spring. In the regime where motors stay attached and the cargo relaxes fast compared with motor stepping (the in vitro regime analyzed by asymptotics), each attached motor moves at velocity $g(f)$. Here $f$ is the force the motor bears, measured against its natural direction of motion and normalized by its stall force. The cargo feels a constant external force $F$, normalized by the typical force of a spring stretched by thermal fluctuations. Positions and the time $t$ are nondimensional. The nondimensional *stallibility* $s$ is the ratio of a typical spring force to the stall force. Thermal fluctuations of the cargo are neglected. The cargo sits at its mean position $\hat Z(x)=(x_1+x_2)/2-F/2$ given the motor positions $x=(x_1,x_2)$, and the motor positions $X=(X_1,X_2)$ solve

$$dX_i=g\big(s[X_i-\hat Z(X)]\big)\,dt+\sqrt\rho\,dW_i,\qquad i=1,2,$$

with independent standard Brownian motions $W_i$. The motor stepping noise $\rho>0$ is the nondimensional diffusivity of a motor's random stepping. With two motors at separation $r=x_1-x_2$, the springs load the motors with forces $s(F\pm r)/2$, so the separation $R=X_1-X_2$ solves

$$dR=\big[g\big(s(F+R)/2\big)-g\big(s(F-R)/2\big)\big]\,dt+\sqrt{2\rho}\,dW_r,$$

where $W_r=(W_1-W_2)/\sqrt2$ is a standard Brownian motion. This is a gradient diffusion with stationary density

$$\pi_R(r;F)=C_R\exp\Big(-\frac1\rho\int_0^r\big[g\big(s(F-r')/2\big)-g\big(s(F+r')/2\big)\big]\,dr'\Big),\qquad r\in\mathbb R,$$

where $C_R$ is the normalizing constant that makes $\pi_R(\cdot\,;F)$ integrate to $1$. The effective cargo velocity $v_2(F)$ is the long-run velocity of the midpoint $(X_1+X_2)/2$. It is the average of $\tfrac12\bigl(g(s(F+r)/2)+g(s(F-r)/2)\bigr)$ against $\pi_R(r;F)\,dr$. A single motor has $v_1(F)=g(sF)$. The noise $\rho>0$ matters. For $\rho=0$ started from $r=0$, the separation stays at $0$, so $v_2(F)=g(sF/2)=v_1(F/2)$. This gives $v_2(0)=v_1(0)$, and the theorem below fails.

**Assumption on the force–velocity curve.** $g$ is smooth, bounded with bounded derivatives, $g(0)=1$, $g(1)=0$, and strictly decreasing. For some $f_*\in(0,\tfrac12)$, $g''(f)<0$ for all $f\in(-\infty,f_*]$ and $g''(f)>0$ for all $f\in[1-f_*,\infty)$. Also $g$ is *strongly concave*: $g(f)+g(-f)$ decreases and $g(1+f)+g(1-f)$ increases in $f>0$. Physically, an assisting force speeds a motor up only slightly, while an equal hindering force slows it a lot.

**Theorem.** Let $g$ satisfy the assumption above and let $\rho>0$. For every $s$ there is $F_c(s)>0$ such that $v_2(F)<v_1(F)$ for all $|F|<F_c(s)$, in particular at zero load.

## Expansion

At zero external load, the two springs exert equal and opposite forces $\pm sr/2$ on the motors, so the cargo velocity is $\tfrac12(g(sr/2)+g(-sr/2))$. By strong concavity, this is strictly below $g(0)=1$ for every $r\ne0$. Averaging over the nondegenerate stationary law of $r$ gives $v_2(0)<v_1(0)$, and continuity extends this to small $F$. Thus the common mean-field assumption that bound motors share the load equally overestimates the speed of multi-motor cargo at low load.

## Sources

- Scott A. McKinley, Avanti Athreya, John Fricks, Peter R. Kramer, "Asymptotic analysis of microtubule-based transport by multiple identical molecular motors", Journal of Theoretical Biology 305 (2012), 54–69, <https://doi.org/10.1016/j.jtbi.2012.03.035>. Published version of arXiv:1111.0684, cited next; locators there refer to the arXiv version.
- S. A. McKinley, A. Athreya, J. Fricks, P. R. Kramer, "Asymptotic Analysis of Microtubule-Based Transport by Multiple Identical Molecular Motors", arXiv:1111.0684 (2011), Proposition 5.1 (Section 5.1). <https://doi.org/10.48550/arXiv.1111.0684>
