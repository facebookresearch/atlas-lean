# Well-posedness and positivity of a five-compartment ER+ breast cancer model

The five-compartment model of ER-positive breast cancer under combined therapy is well posed on $\mathbb R^5_+$ when its half-saturation constants are positive and its dosing schedule is continuous, and it keeps $\mathbb R^5_+$ positively invariant.

**Setting.** Normal cells $N$, tumor cells $T$, immune cells $I$, estrogen $E$ and an immunotherapy agent $M$ evolve by the source's system (1) (Section II)

$$\dot N=N(a_1-b_1N)-\frac{d_1TN}{1+\epsilon T}-l_1NE(1-k),$$

$$\dot T=T(a_2d-b_2T)-g_1IT-m_dT+l_1NE(1-k),$$

$$\dot I=s+\frac{rIT}{o+T}-g_2IT-mI-\frac{l_3IE}{g+E}(1-k)+\frac{p_MIM}{j_M+M},$$

$$\dot E=p(1-k)-\theta E,\qquad \dot M=v_M(t)-n_MM+\frac{\chi MI}{\xi+I}.$$

Following the source's description of its terms (Sections II.A–II.E), $d$ is the ketogenic-diet dose modulating tumor growth, $m_d$ is the tumor death rate due to nutrient starvation, $l_1NE$ is estrogen-induced transformation of normal cells (DNA damage), $d_1TN/(1+\epsilon T)$ is saturated tumor damage to normal tissue, $s$ is the immune source, the saturated terms with half-saturation constants $o$, $g$, $j_M$ and $\xi$ describe tumor-stimulated immune recruitment, the suppression of immune cells by estrogen, the activation of immune cells by immunotherapy and the production of the agent by activated immune cells, and $v_M$ is the immunotherapy dosing schedule. The parameter $k$ enters through the factor $1-k$ on estrogen production, on estrogen-induced transformation and on the suppression of immune cells by estrogen. As in the source's Remark 1, all parameters are non-negative, with $\theta>0$ (Section III.B takes all parameters positive); moreover $k\le1$, and $v_M(t)\ge0$. A solution is a function on $[0,\infty)$ whose derivative, one-sided at $t=0$, equals the right-hand side of the system at every $t\ge0$.

**Theorem.** If $o,g,j_M,\xi>0$ and $v_M$ is continuous on $[0,\infty)$, then for every initial state in $\mathbb R^5_+=[0,\infty)^5$ the system has a unique solution on $[0,\infty)$. For all parameters as above and every dosing schedule $v_M\ge0$, $\mathbb R^5_+$ is positively invariant: a solution whose state lies in $\mathbb R^5_+$ at a time $t_0\ge0$ stays in it at every later time.

## Remarks

The source's Theorem 1 (Section III.A) states that system (1) has a unique solution in $\mathbb R^5_+$, naming neither the initial state nor the time interval nor any hypothesis, and its Remark 1 takes all variables and parameters non-negative. System (1) divides by $o+T$, $g+E$, $j_M+M$ and $\xi+I$, which vanish on the boundary of $\mathbb R^5_+$ when the constant is $0$, and Section III.B takes all parameters positive; the source leaves this hypothesis of Theorem 1 implicit, and the statement takes $o,g,j_M,\xi>0$ for existence and uniqueness. Without it existence fails (derived): with $\xi=0$, $s=\chi=\theta=o=g=j_M=1$, every other parameter $0$, $v_M\equiv0$ and the initial state $(0,0,0,0,1)$, every solution has $I(t)=t$ and, for $t>0$, $\dot M=M$, so $M(t)=e^t$ and $\dot M(0)=1$, while at $t=0$ the right-hand side of the equation for $M$ is $\chi M(0)\cdot0/0$.

The source states no regularity of the dosing schedule $v_M$. The statement takes $v_M$ continuous for existence and uniqueness, the standard hypothesis for solutions in the classical sense above; a step-shaped schedule would need solutions in the sense of Carathéodory. Positive invariance (the source's Theorem 2) needs neither this nor positive half-saturation constants (derived).

The source does not describe $k$ and puts no upper bound on it in Remark 1; its existence conditions for equilibria ask $k<1$ (Lemma 1, for instance). For $k>1$ and $p>0$ the estrogen equation gives $\dot E=p(1-k)<0$ at $E=0$, so $\mathbb R^5_+$ is not positively invariant (derived); the statement takes $k\le1$.

The source does not state that estrogen relaxes to an equilibrium level: the estrogen equation involves no other variable, and solving it gives $E(t)=E^*+(E(0)-E^*)e^{-\theta t}$ for $t\ge0$, with $E^*=p(1-k)/\theta$, so the long-time estrogen level is set by production and clearance alone, reached exponentially at rate $\theta$; the estrogen load $E^*$ scales linearly in $1-k$, and the transformation flux at it, $l_1NE^*(1-k)=l_1p(1-k)^2N/\theta$, quadratically (derived). What the source states is the estrogen value of its equilibria, $\bar E=(1-k)p/\theta$ at its death equilibria $P_{di}$ and at its coexisting equilibrium $P_e$ (Section III.B), while its tumor-free point $P_0$ prints "$\bar E_0=\frac{(1-k)p}{\theta v_M}$" (Section III.B); and the proof of its Theorem 2 notes that $E$ stays bounded. With $k<1$ and $p>0$ the transformation term keeps feeding the tumor compartment: at $E=E^*>0$, any equilibrium with $T=0$ must have $N=0$, so the system has no tumor-free equilibrium with healthy tissue unless $k=1$ (derived). The source's tumor-free point $P_0$ (Section III.B), at which its stability analysis (Section IV) linearizes, has $T=0$ and $\bar N_0>0$, so for $k<1$ and $p>0$ it is not an equilibrium of system (1); the source's stability theorems are not stated here.

## Sources

- Hassnaa Akil and Nadia Idrissi Fatmi, "A mathematical model of Breast cancer (ER+) with excess estrogen: Mixed treatments using Ketogenic diet, endocrine therapy and Immunotherapy", arXiv:2205.11974v1 (2022). Section II (system (1) and its parameters), Section III.A (Theorem 1, Remark 1, Theorem 2 and its proof), Section III.B (the positivity of all parameters, the equilibria and Lemma 1), Section IV (stability analysis). <https://doi.org/10.48550/arXiv.2205.11974>. Published version: Communications in Mathematical Biology and Neuroscience 2023 (2023), Article ID 1, <https://doi.org/10.28919/cmbn/7784>, with Sections 2–4 for Sections II–IV; locators above refer to the arXiv version.
