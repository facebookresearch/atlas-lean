# Two identical molecular motors can be slower than one

**Model.** A cargo is towed along a microtubule by processive motors (kinesin or dynein), each tethered to the cargo by a linear spring. In the regime where motors stay attached and the cargo relaxes fast compared with motor stepping (the in vitro regime analyzed by asymptotics), each attached motor moves at velocity $g(f)$, a function of the force $f$ it bears normalized by its stall force, and the cargo feels a constant external force $F$ (normalized). The nondimensional *stallibility* $s$ is the ratio of a typical spring force to the stall force. Items 1 and 2 below use the source's semi-deterministic approximation (its Section 5.1): the cargo sits at its mean position $\hat Z(x)=(x_1+x_2)/2-F/2$ given the motor positions $x=(x_1,x_2)$, and the motors solve

$$dX_i=g\big(s[X_i-\hat Z(X)]\big)\,dt+\sqrt\rho\,dW_i,\qquad i=1,2,$$

with independent Brownian motions $W_i$ and motor stepping noise $\rho>0$ (the source's (19)). With two motors at separation $r=x_1-x_2$, the springs load the motors with forces $s(F\pm r)/2$, so the separation $R=X_1-X_2$ solves

$$dR=\big[g\big(s(F+R)/2\big)-g\big(s(F-R)/2\big)\big]\,dt+\sqrt{2\rho}\,dW_r$$

(the source's (20)), a gradient diffusion with stationary density

$$\pi_R(r;F)=C_R\exp\Big(-\frac1\rho\int_0^r\big[g\big(s(F-r')/2\big)-g\big(s(F+r')/2\big)\big]\,dr'\Big),\qquad r\in\mathbb R,$$

with $C_R$ a normalizing constant (the source's (21), whose integral from $-\infty$ differs only in the constant). The effective cargo velocity $v_2(F)$ is the average of $\tfrac12\bigl(g(s(F+r)/2)+g(s(F-r)/2)\bigr)$ against $\pi_R(r;F)\,dr$ (the source's (22)); a single motor has $v_1(F)=g(sF)$. The noise $\rho>0$ matters: the source calls stochasticity in motor position "crucial", and for $\rho=0$ started from $r=0$ the separation stays at $0$, so $v_2(F)=g(sF/2)=v_1(F/2)$, giving $v_2(0)=v_1(0)$ and $F_2^*=2F_1^*$, and items 1 and 2 fail.

**Assumption on the force–velocity curve.** $g$ is smooth, bounded with bounded derivatives, $g(0)=1$, $g(1)=0$, strictly decreasing, with $g''(f)<0$ for all $f\in(-\infty,f_*]$ and $g''(f)>0$ for all $f\in[1-f_*,\infty)$ for some $f_*\in(0,\tfrac12)$ (the source's Assumption 1(ii); Lemma 5.3, on which item 3 rests, uses the bound $g''(f)+g''(-f)<-m$ on $[-f_*,f_*]$ for some $m>0$, which needs the strict inequality; plain concavity does not give it), and *strongly concave*: $g(f)+g(-f)$ decreases and $g(1+f)+g(1-f)$ increases in $f>0$. Physically, an assisting force speeds a motor up only slightly while an equal hindering force slows it a lot.

**Theorem.**

1. *(Two motors can be slower than one.)* For every $s$ there is $F_c(s)>0$ such that $v_2(F)<v_1(F)$ for all $|F|<F_c(s)$, in particular at zero load. (The source's Proposition 5.1 prints "for all $\tilde\theta<\tilde\theta_c(s)$"; its proof establishes the case $\tilde\theta=0$ and extends it by continuity to "some open interval containing the origin", which gives $|F|<F_c(s)$.)
2. *(Superadditive stall force.)* If $s<1$, the stall forces $F_j^*=\min\{F:v_j(F)\le0\}$ satisfy

$$F_2^*>2F_1^* .$$

3. *(Including cargo fluctuations.)* When the thermal fluctuations of the cargo position are kept (the source's Section 5.3), write $\mathcal{A}_g(m,\sigma^2)$ for the average of $g$ against the normal law with mean $m$ and variance $\sigma^2$. Then a single motor has velocity $\mathcal{A}_g(sF, s^2/2)$. With two motors at positions $x=(x_1,x_2)$ and load $F$, motor $i$ has the cargo-averaged drift $\bar g_i(x;F)=\int_{\mathbb R}g\big(s(x_i-z)\big)\,\pi_Z(z;x,F)\,dz$, where $\pi_Z(\cdot\,;x,F)$ is the Gaussian stationary density of the cargo position given the motor positions and the load (the source's (9)–(10), with $F$ its $\tilde\theta$), and $v_2(F)$ is the average of $\tfrac12\big(\bar g_1(x;F)+\bar g_2(x;F)\big)$ over the stationary law of the motor configuration under load $F$. At zero load the drifts depend only on the signed separation $r=x_1-x_2$: with $G(r):=\mathcal{A}_g(-rs/2, s^2/4)$, $\bar g_1(x;0)=G(-r)$ and $\bar g_2(x;0)=G(r)$, since $s(x_1-z)$ and $s(x_2-z)$ are normal with means $sr/2$ and $-sr/2$ and variance $s^2/4$ under $\pi_Z(\cdot\,;x,0)$. So $v_2(0)$ is the average of $\tfrac12(G(r)+G(-r))$ against the stationary law $\pi_R(r;0)\propto\exp\big(-\frac1\rho\int_0^r(G(r')-G(-r'))\,dr'\big)$ of the separation (the source's (21) with this $G$). The source's (29) prints "$G(r)\equiv\bar g_1(x;0)=\bar g_2(x;0)=A[g]\big(\frac{-rs}{2},\frac{s^2}{4}\big)$"; the equality $\bar g_1(x;0)=\bar g_2(x;0)$ is false for $r\neq0$, because $G$ is strictly increasing ($g$ is strictly decreasing), and the page uses $\bar g_1(x;0)=G(-r)$, $\bar g_2(x;0)=G(r)$; the symmetric combination $\tfrac12(G(r)+G(-r))$ that the source's proof uses is unchanged. There is $s_*>0$ such that for every $s<s_*$ the key estimate $\tfrac12(G(r)+G(-r))<G(0)$ holds for all $r>0$ (the source's Lemma 5.3), and averaging it against $\pi_R(r;0)$ gives $v_2(0)<G(0)=\mathcal{A}_g(0,s^2/4)$.

Thus the common mean-field assumption that bound motors share the load equally overestimates the speed of multi-motor cargo at low load and underestimates its stall force.

## Expansion

At zero external load the two springs exert equal and opposite forces $\pm sr/2$ on the motors, so the cargo velocity is $\tfrac12(g(sr/2)+g(-sr/2))$, which by strong concavity is strictly below $g(0)=1$ for every $r\ne0$; averaging over the nondegenerate stationary law of $r$ gives $v_2(0)<v_1(0)$, and continuity extends this to small $F$. Near stall the convexity of $g$ above $1-f_*$ reverses the inequality: unequal loading lets the less-loaded motor keep pulling, so the pair resists more than twice the single-motor stall force. The effective velocity and diffusivity come from a homogenization (law of large numbers plus central limit theorem) of the slow motor positions driven by the fast cargo fluctuations, $M(t)\approx v_2t+\sqrt{2D_2t}\,Z$.

## Remarks

- The source's Theorem 5.4 also asserts $s_*,\theta_*>0$ with $v_2(F)<v_1(F)$ for all $s<s_*$ and $|F|<\theta_*$. This page does not state it, because the source's proof does not establish it. The proof combines $v_2(0)<G(0)$ with the claim $G(0)<v_1(0)$, and that last inequality is reversed: with $\eta(f)=g(f)+g(-f)$, which Assumption 1 makes decreasing for $f>0$, the source's own formulas give $G(0)=\frac1{\sqrt\pi}\int_0^\infty\eta(sy/\sqrt2)\,e^{-y^2}\,dy$ and $v_1(0)=\frac1{\sqrt\pi}\int_0^\infty\eta(sy)\,e^{-y^2}\,dy$, so $G(0)\ge v_1(0)$. The estimate $v_2(0)<G(0)$ therefore does not decide whether $v_2(0)<v_1(0)$ when cargo fluctuations are kept.

## Sources

- Scott A. McKinley, Avanti Athreya, John Fricks, Peter R. Kramer, "Asymptotic analysis of microtubule-based transport by multiple identical molecular motors", Journal of Theoretical Biology 305 (2012), 54–69, <https://doi.org/10.1016/j.jtbi.2012.03.035>. Published version of arXiv:1111.0684, cited next; locators there refer to the arXiv version.
- S. A. McKinley, A. Athreya, J. Fricks, P. R. Kramer, "Asymptotic Analysis of Microtubule-Based Transport by Multiple Identical Molecular Motors", arXiv:1111.0684 (2011), Assumption 1, Section 5 (Propositions 5.1–5.2, Lemma 5.3, Theorem 5.4) and the effective drift–diffusion limit preceding them. <https://doi.org/10.48550/arXiv.1111.0684>
