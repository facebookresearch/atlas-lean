# Unique solutions of an ER+ breast cancer model

This page asks when a five-compartment model of ER-positive breast cancer under combined therapy (ketogenic diet, endocrine therapy and immunotherapy) is well posed. The model couples normal cells, tumor cells, immune cells, estrogen and an immunotherapy agent. The question is whether every non-negative initial state has exactly one solution for all future time.

**Setting.** Normal cells $N$, tumor cells $T$, immune cells $I$, estrogen $E$ and an immunotherapy agent $M$ evolve by the system

$$\dot N=N(a_1-b_1N)-\frac{d_1TN}{1+\epsilon T}-l_1NE(1-k),$$

$$\dot T=T(a_2d-b_2T)-g_1IT-m_dT+l_1NE(1-k),$$

$$\dot I=s+\frac{rIT}{o+T}-g_2IT-mI-\frac{l_3IE}{g+E}(1-k)+\frac{p_MIM}{j_M+M},$$

$$\dot E=p(1-k)-\theta E,\qquad \dot M=v_M(t)-n_MM+\frac{\chi MI}{\xi+I}.$$

In the equation for normal cells, $a_1$ is their logistic growth rate and $b_1$ their natural death coefficient. The term $d_1TN/(1+\epsilon T)$ is saturated tumor damage to normal tissue, with inhibition rate $d_1$ and saturation constant $\epsilon$. The term $l_1NE(1-k)$ is estrogen-induced transformation of normal cells into tumor cells (DNA damage), at rate $l_1$.

In the tumor equation, $d$ is the ketogenic-diet dose modulating tumor growth, $a_2$ is the tumor growth rate that $d$ multiplies and $b_2$ is the coefficient limiting tumor growth. The rate $g_1$ governs removal of tumor cells by immune cells, and $m_d$ is the tumor death rate due to nutrient starvation.

In the immune equation, $s$ is the constant immune source. The term $rIT/(o+T)$ is tumor-stimulated immune recruitment, with response rate $r$ and half-saturation constant $o$. The coefficient $g_2$ is the inactivation of immune cells by tumor cells, and $m$ is the natural death rate of immune cells. The term $l_3IE/(g+E)$ is the suppression of immune cells by estrogen, with suppression rate $l_3$ and half-saturation constant $g$. The term $p_MIM/(j_M+M)$ is the activation of immune cells by immunotherapy, with activation rate $p_M$ and half-saturation constant $j_M$.

In the estrogen equation, $p$ is the estrogen source rate and $\theta$ its decay rate. In the agent equation, $v_M(t)$ is the immunotherapy dosing schedule and $n_M$ the turnover rate of the agent. The term $\chi MI/(\xi+I)$ is the production of the agent by activated immune cells, with rate $\chi$ and half-saturation constant $\xi$.

The parameter $k$ enters through the factor $1-k$ on estrogen production, on estrogen-induced transformation and on the suppression of immune cells by estrogen. All parameters are non-negative constants, with $\theta>0$; moreover $k\le1$, and $v_M(t)\ge0$ for $t\ge0$. A solution is a function $(N,T,I,E,M)$ on $[0,\infty)$ whose derivative, one-sided at $t=0$, equals the right-hand side of the system at every $t\ge0$.

**Theorem.** If $o,g,j_M,\xi>0$ and $v_M$ is continuous on $[0,\infty)$, then for every initial state in $\mathbb R^5_+=[0,\infty)^5$ the system has a unique solution on $[0,\infty)$.

## Remarks

The system divides by $o+T$, $g+E$, $j_M+M$ and $\xi+I$, which vanish on the boundary of $\mathbb R^5_+$ when the constant is $0$. The statement therefore takes $o,g,j_M,\xi>0$ for existence and uniqueness.

Without this hypothesis existence fails (derived). Take $\xi=0$, $s=\chi=\theta=o=g=j_M=1$, every other parameter $0$, $v_M\equiv0$ and the initial state $(0,0,0,0,1)$. Every solution then has $I(t)=t$ and, for $t>0$, $\dot M=M$, so $M(t)=e^t$ and $\dot M(0)=1$. At $t=0$, however, the right-hand side of the equation for $M$ is $\chi M(0)\cdot0/0$.

The statement takes $v_M$ continuous, the standard hypothesis for solutions in the classical sense above. A step-shaped schedule would need solutions in the sense of Carathéodory.

## Sources

- Hassnaa Akil and Nadia Idrissi Fatmi, "A mathematical model of Breast cancer (ER+) with excess estrogen: Mixed treatments using Ketogenic diet, endocrine therapy and Immunotherapy", arXiv:2205.11974v1 (2022). Section III.A (Theorem 1). <https://doi.org/10.48550/arXiv.2205.11974>. Published version: Communications in Mathematical Biology and Neuroscience 2023 (2023), Article ID 1, <https://doi.org/10.28919/cmbn/7784>, with Section 3 for Section III; locators above refer to the arXiv version.
