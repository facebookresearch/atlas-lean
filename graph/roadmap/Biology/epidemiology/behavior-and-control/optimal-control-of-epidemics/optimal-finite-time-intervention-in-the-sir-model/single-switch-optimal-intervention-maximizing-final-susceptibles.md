# Single-switch optimal intervention maximizing final susceptibles

**Model.** Let $\gamma>0$, $\sigma_0>0$, $T>0$ and an initial state $x_0>0$, $y_0>0$ with $x_0+y_0\le1$. Let $(S,I,R)$ be the uncontrolled SIR trajectory

$$S'=-\gamma\sigma_0 SI,\qquad I'=\gamma\sigma_0 SI-\gamma I,\qquad R'=\gamma I,\qquad S(0)=x_0,\ I(0)=y_0.$$

A controlled trajectory $(x,y)$ on $[0,T]$ from $(x_0,y_0)$ for a control $\sigma$ solves $x'=-\gamma\sigma(t)xy$, $y'=\gamma\sigma(t)xy-\gamma y$; a control is admissible when it is measurable with $0\le\sigma(t)\le\sigma_0$ for almost every $t\in[0,T]$. The final susceptible fraction reached when the epidemic runs on with $\sigma=\sigma_0$ after $T$ is

$$x_\infty(x,y)=-\frac{1}{\sigma_0}W_0\big(-\sigma_0\,x\,e^{-\sigma_0(x+y)}\big),$$

with $W_0$ the principal branch of the Lambert $W$ function.

**Theorem.** Let the switching time $t^\ast$ be $0$ if $x_0\le\dfrac{1}{\sigma_0(1-e^{-\gamma T})}$, and otherwise the unique $t^\ast\in(0,T)$ with

$$S(t^\ast)=\frac{1}{\sigma_0\big(1-e^{-\gamma(T-t^\ast)}\big)},$$

and let $(x^\ast,y^\ast)$ be a controlled trajectory on $[0,T]$ from $(x_0,y_0)$ for the single-switch control $\sigma^\ast(t)=\sigma_0$ for $t<t^\ast$ and $\sigma^\ast(t)=0$ for $t^\ast\le t\le T$. Then for every admissible control $\sigma$ and every controlled trajectory $(x,y)$ on $[0,T]$ from $(x_0,y_0)$ for $\sigma$:

1. $x_\infty\big(x(T),y(T)\big)\le x_\infty\big(x^\ast(T),y^\ast(T)\big)$;
2. if equality holds, then $\sigma(t)=\sigma^\ast(t)$ for almost every $t\in[0,T]$.

## Sources

- D. I. Ketcheson, "Optimal control of an SIR epidemic through finite-time non-pharmaceutical intervention", Journal of Mathematical Biology 83 (2021), 7, Sections 2–3 (Eqs. (1)–(23), Lemmas 1–4, Theorems 1–3), <https://doi.org/10.1007/s00285-021-01628-9>, PMCID: PMC8235921.
