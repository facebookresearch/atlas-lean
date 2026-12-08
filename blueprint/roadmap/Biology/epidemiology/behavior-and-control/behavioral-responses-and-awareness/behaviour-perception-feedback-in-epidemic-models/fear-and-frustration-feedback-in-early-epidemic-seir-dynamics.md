# Fear and frustration feedback in early-epidemic SEIR dynamics

**Model.** Early in an
outbreak ($S\approx N$), social distancing responds to perceived risk: fear of infection rises as a
Hill function of new daily infections $\lambda E$ with threshold $M>0$ and steepness $q\ge1$, while
frustration with distancing reduces compliance by at most a fraction $\omega^*\in[0,1]$. Assuming
perception equilibrates fast, the reduced system is

$$ E'=\beta\Big(1-\frac{(\lambda E)^q}{M^q+(1+\omega^*)(\lambda E)^q}\Big)I-\lambda E,\qquad
I'=\lambda E-\gamma I, $$

with transmission rate $\beta\ge0$, incubation rate $\lambda>0$ and recovery rate $\gamma>0$;
$\omega^*=0$ is the case without frustration. Besides the disease-free state $(0,0)$, there is the
endemic state

$$ (\bar E,\bar I)=\Big(\frac M\lambda\,\Theta^{1/q},\ \frac M\gamma\,\Theta^{1/q}\Big),\qquad
\Theta=\frac{\beta-\gamma}{\gamma-\omega^*(\beta-\gamma)}, $$

which is a positive equilibrium iff $0\lt \beta-\gamma$ and $\omega^*(\beta-\gamma)\lt \gamma$. An
equilibrium $a$ is called stable if nearby nonnegative starts give global nonnegative solutions
with $\|x(t)-a\|\le Ce^{-\alpha t}\|x(0)-a\|$, for some constants $C,\alpha>0$.

**Theorem.**
1.  If $\beta\lt \gamma$, the disease-free state is the only nonnegative equilibrium and it is stable.
2.  If $0\lt \beta-\gamma$ and $\omega^*(\beta-\gamma)\lt \gamma$, the disease-free state is unstable, and
   the disease-free and endemic states are the only nonnegative equilibria; the endemic state is
   positive and stable, its Jacobian is that of a stable node, and every global nonnegative
   solution starting near it converges to it with each coordinate eventually monotone.
3.  If $\gamma\lt \omega^*(\beta-\gamma)$, the disease-free state is the only nonnegative equilibrium
   and it is unstable; every nonnegative initial state with $E+I>0$ starts a global solution,
   along which $E\to\infty$ and $I\to\infty$.

## Sources

- Matthew D. Johnston, Bruce Pell, "A Dynamical Framework for Modeling Fear of Infection and Frustration with Social Distancing in COVID-19 Spread", arXiv:2008.06023: Section 2 (behaviour–perception SEIR model); Section 3.1 (reduced models); Appendix A: reduced direct system, endemic steady state and Theorem A.1. <https://doi.org/10.48550/arXiv.2008.06023>
