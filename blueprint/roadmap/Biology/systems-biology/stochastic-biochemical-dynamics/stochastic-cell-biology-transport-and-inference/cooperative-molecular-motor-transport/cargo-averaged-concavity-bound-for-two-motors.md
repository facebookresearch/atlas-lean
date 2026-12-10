# Cargo-averaged concavity bound for two motors

This page studies two identical processive motors that tow a cargo along a microtubule at zero external load, with the thermal fluctuations of the cargo position kept. It asks how the symmetric average of a motor's cargo-averaged drift compares with its value at zero motor separation, and what this gives for the long-run cargo velocity.

**Model.** A cargo is towed along a microtubule by processive motors (kinesin or dynein), each tethered to the cargo by a linear spring. In the regime where motors stay attached and the cargo relaxes fast compared with motor stepping (the in vitro regime analyzed by asymptotics), each attached motor moves at velocity $g(f)$. Here $f$ is the force the motor bears, measured against its natural direction of motion and normalized by its stall force. The cargo feels a constant external force $F$, normalized by the typical force of a spring stretched by thermal fluctuations. Positions and the time $t$ are nondimensional. The nondimensional *stallibility* $s$ is the ratio of a typical spring force to the stall force.

The thermal fluctuations of the cargo position are kept. Write $\mathcal{A}_g(m,\sigma^2)=\int_{\mathbb R}g(y)\,(2\pi\sigma^2)^{-1/2}e^{-(y-m)^2/(2\sigma^2)}\,dy$ for the average of $g$ against the normal law with mean $m$ and variance $\sigma^2$. Given one motor at $x$ and load $F$, the cargo position is normal with mean $x-F$ and variance $1/2$, so a single motor has velocity $v_1(F)=\mathcal{A}_g(sF, s^2/2)$. With two motors at positions $x=(x_1,x_2)$ and load $F$, the cargo position has the Gaussian stationary density

$$\pi_Z(z;x,F)=\sqrt{\tfrac2\pi}\,\exp\Big(-2\big(z-\big[\tfrac{x_1+x_2}2-\tfrac F2\big]\big)^2\Big),$$

which has mean $(x_1+x_2)/2-F/2$ and variance $1/4$. Motor $i$ has the cargo-averaged drift $\bar g_i(x;F)=\int_{\mathbb R}g\big(s(x_i-z)\big)\,\pi_Z(z;x,F)\,dz$. The motor positions $X=(X_1,X_2)$ solve $dX_i=\bar g_i(X;F)\,dt+\sqrt\rho\,dW_i$, with independent standard Brownian motions $W_i$ and motor stepping noise $\rho>0$, the nondimensional diffusivity of a motor's random stepping. The effective velocity $v_2(F)$ is the average of $\tfrac12\big(\bar g_1(x;F)+\bar g_2(x;F)\big)$ over the stationary law of the motor configuration under load $F$.

At zero load, the drifts depend only on the signed separation $r=x_1-x_2$. With $G(r):=\mathcal{A}_g(-rs/2, s^2/4)$, we have $\bar g_1(x;0)=G(-r)$ and $\bar g_2(x;0)=G(r)$. This holds because $s(x_1-z)$ and $s(x_2-z)$ are normal with means $sr/2$ and $-sr/2$ and variance $s^2/4$ under $\pi_Z(\cdot\,;x,0)$. The separation $R=X_1-X_2$ solves $dR=[G(-R)-G(R)]\,dt+\sqrt{2\rho}\,dW_r$ with the standard Brownian motion $W_r=(W_1-W_2)/\sqrt2$. Its stationary law is $\pi_R(r;0)\propto\exp\big(-\frac1\rho\int_0^r(G(r')-G(-r'))\,dr'\big)$, normalized to integrate to $1$. So $v_2(0)$ is the average of $\tfrac12(G(r)+G(-r))$ against $\pi_R(r;0)\,dr$.

**Assumption on the force–velocity curve.** $g$ is smooth, bounded with bounded derivatives, $g(0)=1$, $g(1)=0$, and strictly decreasing. For some $f_*\in(0,\tfrac12)$, $g''(f)<0$ for all $f\in(-\infty,f_*]$ and $g''(f)>0$ for all $f\in[1-f_*,\infty)$. The strict inequality matters: the proof of the estimate below uses the bound $g''(f)+g''(-f)<-m$ on $[-f_*,f_*]$ for some $m>0$, and plain concavity does not give it. Also $g$ is *strongly concave*: $g(f)+g(-f)$ decreases and $g(1+f)+g(1-f)$ increases in $f>0$. Physically, an assisting force speeds a motor up only slightly, while an equal hindering force slows it a lot.

**Lemma.** Let $g$ satisfy the assumption above and let $\rho>0$. There is $s_*>0$ such that for every $s<s_*$ the key estimate $\tfrac12(G(r)+G(-r))<G(0)$ holds for all $r>0$, and averaging it against $\pi_R(r;0)$ gives $v_2(0)<G(0)=\mathcal{A}_g(0,s^2/4)$.

## Expansion

The effective velocity and diffusivity come from a homogenization (law of large numbers plus central limit theorem) of the slow motor positions driven by the fast cargo fluctuations. For the midpoint $M(t)=(X_1(t)+X_2(t))/2$, this gives $M(t)\approx v_2t+\sqrt{2D_2t}\,Z$, where $D_2$ is the effective diffusivity and $Z$ is a standard normal variable.

## Remarks

- The source's (29) prints $G(r)\equiv\bar g_1(x;0)=\bar g_2(x;0)=A[g]\big(\frac{-rs}{2},\frac{s^2}{4}\big)$. The equality $\bar g_1(x;0)=\bar g_2(x;0)$ is false for $r\neq0$, because $G$ is strictly increasing ($g$ is strictly decreasing). This page uses $\bar g_1(x;0)=G(-r)$ and $\bar g_2(x;0)=G(r)$. The symmetric combination $\tfrac12(G(r)+G(-r))$ that the source's proof uses is unchanged.
- The source's Theorem 5.4 also asserts $s_*,\theta_*>0$ with $v_2(F)<v_1(F)$ for all $s<s_*$ and $|F|<\theta_*$. This page does not state it, because the source's proof does not establish it. The proof combines $v_2(0)<G(0)$ with the claim $G(0)<v_1(0)$, and that last inequality is reversed. With $\eta(f)=g(f)+g(-f)$, which the assumption makes decreasing for $f>0$, the source's own formulas give $G(0)=\frac1{\sqrt\pi}\int_0^\infty\eta(sy/\sqrt2)\,e^{-y^2}\,dy$ and $v_1(0)=\frac1{\sqrt\pi}\int_0^\infty\eta(sy)\,e^{-y^2}\,dy$, so $G(0)\ge v_1(0)$. The estimate $v_2(0)<G(0)$ therefore does not decide whether $v_2(0)<v_1(0)$ when cargo fluctuations are kept.

## Sources

- Scott A. McKinley, Avanti Athreya, John Fricks, Peter R. Kramer, "Asymptotic analysis of microtubule-based transport by multiple identical molecular motors", Journal of Theoretical Biology 305 (2012), 54–69, <https://doi.org/10.1016/j.jtbi.2012.03.035>. Published version of arXiv:1111.0684, cited next; locators there refer to the arXiv version.
- S. A. McKinley, A. Athreya, J. Fricks, P. R. Kramer, "Asymptotic Analysis of Microtubule-Based Transport by Multiple Identical Molecular Motors", arXiv:1111.0684 (2011), Lemma 5.3 and the proof of Theorem 5.4 (Section 5.3). <https://doi.org/10.48550/arXiv.1111.0684>
