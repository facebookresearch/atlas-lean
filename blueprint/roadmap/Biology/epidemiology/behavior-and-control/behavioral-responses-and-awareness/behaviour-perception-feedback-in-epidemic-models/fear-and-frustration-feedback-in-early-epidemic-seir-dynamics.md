# Fear and frustration feedback in early-epidemic SEIR dynamics

**Model.** Early in an
outbreak ($S\approx N$), social distancing responds to perceived risk: fear of infection rises as a
Hill function of new daily infections $\lambda E$ with threshold $M>0$ and steepness $q\ge1$, while
frustration with distancing reduces compliance by at most a fraction $\omega^*\in[0,1]$. Assuming
perception equilibrates fast, the reduced system is

$$ E'=\beta\Big(1-\frac{(\lambda E)^q}{M^q+(1+\omega^*)(\lambda E)^q}\Big)I-\lambda E,\qquad
I'=\lambda E-\gamma I, $$

with transmission rate $\beta$, incubation rate $\lambda$ and recovery rate $\gamma$; $\omega^*=0$
is the case without frustration. Besides the disease-free state $(0,0)$, there is the endemic state

$$ (\bar E,\bar I)=\Big(\frac M\lambda\,\Theta^{1/q},\ \frac M\gamma\,\Theta^{1/q}\Big),\qquad
\Theta=\frac{\beta-\gamma}{\gamma-\omega^*(\beta-\gamma)}, $$

which is positive iff $0\lt \beta-\gamma\lt \gamma/\omega^*$.

**Theorem.**
1.  If $\beta\lt \gamma$, only the disease-free state exists and it is asymptotically stable.
2.  If $0\lt \beta-\gamma\lt \gamma/\omega^*$, the disease-free state is unstable and the endemic state is
   positive and asymptotically stable; nearby trajectories approach it without oscillation.
3.  If $\beta-\gamma>\gamma/\omega^*$, only the disease-free state exists, it is unstable, and
   solutions grow without bound.

## Sources

- Matthew D. Johnston, Bruce Pell, "A Dynamical Framework for Modeling Fear of Infection and Frustration with Social Distancing in COVID-19 Spread", arXiv:2008.06023: Section 2 (behaviour–perception SEIR model); Section 3.1 (reduced models); Appendix A: reduced direct system, endemic steady state and Theorem A.1, with Theorems A.2–A.3 for the delayed-perception variants. <https://doi.org/10.48550/arXiv.2008.06023>
