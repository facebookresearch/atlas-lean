# Competition thresholds in the additional-food predator–pest model

**Model.** Suppose the additional food (quantity $\xi$, quality $\alpha$) also induces intraspecific competition among predators, at a rate proportional to $\xi$:

$$\frac{dx}{dt}=x\Big(1-\frac x\gamma\Big)-\frac{xy}{1+\alpha\xi+x},\qquad \frac{dy}{dt}=\frac{\beta(x+\xi)y}{1+\alpha\xi+x}-\delta y-c\,\xi\,y^2,$$

with pest carrying capacity $\gamma$, conversion efficiency $\beta$, predator mortality $\delta$ and competition coefficient $c>0$. The pest-free state is $(0,y^*)$ with $y^*=\big((\beta-\delta\alpha)\xi-\delta\big)/\big(c\xi(1+\alpha\xi)\big)$. The pest and predator nullclines are $y=f(x)=(1-x/\gamma)(1+\alpha\xi+x)$ and $y=g(x)=\big(\beta(x+\xi)/(1+\alpha\xi+x)-\delta\big)/(c\xi)$; $f$ attains its maximum over $\mathbb R$ at $x_m=(\gamma-1-\alpha\xi)/2$, and $g(0)=y^*$.

**Theorem.** Assume $\alpha<1$, $\beta>\delta\alpha$ and $\dfrac{\delta}{\beta-\delta\alpha}<\xi<\dfrac1{1-\alpha}$, and define

$$c_2^*=\frac{4\gamma(\beta-\delta)}{\xi(1+\alpha\xi+\gamma)^2},\qquad c_3^*=\frac{(\beta-\delta\alpha)\xi-\delta}{\xi(1+\alpha\xi)^2}.$$

1. If $c>c_3^*$, the pest-free state $(0,y^*)$ is a saddle and there are one or three interior equilibria. If $c>\dfrac1{2\xi(1+\alpha\xi)}$, Dulac's criterion with the factor $1/(xy)$ rules out periodic orbits in the open quadrant; hence if $c>\max\Big(c_3^*,\ \dfrac1{2\xi(1+\alpha\xi)}\Big)$ and the interior equilibrium is unique, it is globally attracting (pest and predator coexist).
2. If $c<c_3^*$, then $(0,y^*)$ is locally stable. If moreover $\gamma>1+\alpha\xi$ and $c_2^*<c<c_3^*$, there are exactly two interior equilibria, so bistability between pest eradication and coexistence is possible.
3. If $\gamma>1+\alpha\xi$ and $c<c_1^*=\min\Big(c_2^*,\ c_3^*,\ \dfrac{4\beta}{\xi}\,\dfrac{1+\alpha\xi-\xi}{(1+\alpha\xi+\gamma)^2}\,\dfrac{\gamma}{\gamma-(1+\alpha\xi)}\Big)$, then $(0,y^*)$ is globally stable and no interior equilibrium exists: the pest is eradicated with a bounded predator population. (The source prints the first power $1+\alpha\xi+\gamma$ instead of $(1+\alpha\xi+\gamma)^2$ in the third bound, both in the statement of Theorem 5.7, equation (12), and in its proof, equation (15); the proof uses $g'(x_m)=4\beta(1+\alpha\xi-\xi)/(c\xi(1+\alpha\xi+\gamma)^2)>f'(0)$, which requires the square. Without squaring, $\alpha=0.1$, $\beta=2$, $\delta=0.2$, $\xi=1$, $\gamma=1.3$, $c=1.4708$ satisfies the printed bound yet has two interior equilibria.)

Theorems 5.6 and 5.5 of the source state the second clause of item 1 under $c>1/(2\xi(1+\alpha\xi))$ alone and item 2 under $c_2^*<c<c_3^*$ alone; their proofs use more. The proof of Theorem 5.6 also needs $(0,y^*)$ to be a saddle ($c>c_3^*$) and does not show that the interior equilibrium is unique; the proof of Theorem 5.5 places the maximum of the pest nullcline at $x=(\gamma-1-\alpha\xi)/2$, which is positive only if $\gamma>1+\alpha\xi$. The statements as printed fail: with $\alpha=0.1$, $\beta=2$, $\delta=0.2$, $\xi=1$ and $c=1$ we have $c>1/2.2$ but $c<c_3^*=1.78/1.21$, and $(0,y^*)$ with $y^*\approx1.618>1+\alpha\xi$ is a stable node (eigenvalues about $-0.471$ and $-1.618$); with the same values, $\gamma=0.5$ and $c=1.44$ (so $c_2^*=1.40625<c<c_3^*$), the pest nullcline $(1-2x)(1.1+x)$ decreases from $1.1$ on $[0,0.5]$ while the predator nullcline increases from about $1.124$, so there is no interior equilibrium. Under $\gamma>1+\alpha\xi$ the argument of Theorem 5.5 goes through: the pest nullcline lies below the increasing predator nullcline at $x=0$ and $x=\gamma$ and above its horizontal asymptote $(\beta-\delta)/(c\xi)$ at its maximum, so they cross on each side of the maximum, and since interior equilibria are the roots in $(0,\gamma)$ of a cubic there are exactly two.

For $\xi>1/(1-\alpha)$, increasing $c$ through $c_3^*$ is a transcritical bifurcation of the pest-free state (Theorem 6.1); a pitchfork bifurcation and a codimension-two pitchfork–transcritical organizing center can occur in the $(c,\xi)$ plane under the additional conditions of Theorems 6.2 and 6.4 (namely $\gamma<1+\alpha\xi$ and $y^*<1+\alpha\xi$ for Theorem 6.2, and $\gamma<1+\alpha\xi$, $b_1^2-4a_1c_1=0$, $-b_1/(2a_1)>0$ with $a_1=(\beta-\delta\alpha)\alpha$, $b_1=-(\beta-\delta\alpha)(\gamma-1)+\beta\gamma(1-\alpha)+\delta\alpha$, $c_1=\beta\gamma-\delta+\delta\gamma$ for Theorem 6.4, involving a negative equilibrium per Remark 3).

## Depends on

- [Infinite-time predator blow-up under abundant additional food](infinite-time-predator-blow-up-under-abundant-additional-food.md)

## Expansion

The quadratic loss $c\xi y^2$ keeps the predator density bounded ($\limsup y \le (\beta-\delta)/(c\xi)$; with pests present it can exceed $y^*$), removing the blow-up. Linearizing at $(0,y^*)$, the pest's invasion rate is $1-y^*/(1+\alpha\xi)$, which is negative exactly when $c<c_3^*$; so weak competition keeps the predator dense enough to exclude the pest, while strong competition lets the pest invade. Interior equilibria are roots of a cubic obtained by intersecting the hump-shaped pest nullcline with the predator nullcline, which is concave down for $\xi<1/(1-\alpha)$; the discriminant governs whether one, two or three intersections exist. Biocontrol therefore succeeds with bounded predators only for an intermediate window of additional food and sufficiently weak food-induced competition.

## Sources

- Rana D. Parshad, Sureni Wickramsooriya, Kwadwo Antwi-Fordjour and Aniket Banerjee, "Additional Food Causes Predators to Explode — Unless the Predators Compete", International Journal of Bifurcation and Chaos 33 (2023), 2350034, <https://doi.org/10.1142/s0218127423500347>; numbering as in arXiv:2208.00153: Section 3 (model with competition), Theorem 4.4, Theorems 5.5, 5.6 and 5.7, and Section 6 (Theorems on transcritical, pitchfork and organizing-center bifurcations).
