# Dynamical compensation of hormone–functional-mass circuits

When a regulated variable controls the growth of the tissue that secretes the hormone regulating it, the circuit's output response to any input is independent of the hormone's efficacy and of the secretion per unit of tissue mass. In the beta-cell–insulin–glucose model this makes the glucose response to any meal independent of insulin sensitivity and of insulin secretion per cell.

**Setting.** Let $n\ge1$, fixed constants $\mu_1,\dots,\mu_n$ and $\eta_1,\dots,\eta_{n-1}$, and differentiable functions $g$, $\ell$, $k$, with $g$ positively homogeneous in its first argument:

$$g(r\,a,b)=r\,g(a,b)\qquad\text{for all }r>0,\ a>0,\ b>0 .$$

For parameters $p=(p_1,p_2)\in P=\mathbb R_{>0}^2$, states $x\in X=\mathbb R_{>0}^{n+2}$ and inputs $u\ge0$ consider

$$\dot x_1=g(p_2x_{n+1},x_{n+2})-\mu_1x_1,\qquad \dot x_i=\eta_{i-1}x_{i-1}-\mu_ix_i\quad(2\le i\le n),$$

$$\dot x_{n+1}=x_{n+1}\,\ell(x_{n+2}),\qquad \dot x_{n+2}=k(p_1x_1,\dots,p_1x_n,x_{n+2},u),\qquad y=x_{n+2},$$

with unique solutions in $X$ for each piecewise continuous input, and suppose that for each $p$ the system with $u=0$ has a unique steady state $\xi_p\in X$, taken as the initial state. Here $x_1,\dots,x_n$ are the hormone in its compartments, $x_{n+1}$ the functional mass of the secreting tissue, $y=x_{n+2}$ the regulated variable, $p_1$ the hormone's efficacy and $p_2$ the secretion per unit mass.

**Statement.** This family has [dynamical compensation](dynamical-compensation.md) with respect to $(p_1,p_2)$: the output $y(t)$ for any input is the same for all $p\in\mathbb R_{>0}^2$.

**The beta-cell–insulin–glucose model.** With $n=1$, $x_1=I$ (plasma insulin), $x_2=\beta$ (beta-cell functional mass), $x_3=G$ (plasma glucose), $p_1=S_i$ (insulin sensitivity) and $p_2$ the insulin secretion per cell, the circuit is

$$\dot G=u_0+u(t)-(C+S_iI)\,G,\qquad \dot I=p_2\,\beta\,\rho(G)-\gamma I,\qquad \dot\beta=\beta\,h(G),$$

with $u_0,C,\gamma>0$, $\rho$ increasing and positive on $(0,\infty)$ (positivity is this page's restriction), and $h=\lambda_+-\lambda_-$ the net growth rate of functional mass, which vanishes at the glucose set point $G_0$. It is of the form above with $g(a,b)=a\,\rho(b)$, $\mu_1=\gamma$, $\ell=h$ and $k(a,b,u)=u_0+u-(C+a)\,b$, so its glucose response has dynamical compensation with respect to $S_i$ and $p_2$ whenever, as in the Setting, its solutions are unique and stay in $X=\mathbb R^3_{>0}$ for every piecewise continuous input and its steady state for zero input is unique.

## Context

At fixed secretion per cell, the unique zero-input steady states at insulin sensitivities $S_1$ and $S_2$ satisfy $\beta_{S_2}/\beta_{S_1}=I_{S_2}/I_{S_1}=S_1/S_2$, by the equivariance below. This is a comparison of equilibria, not a convergence claim after a parameter step. The source's discussion of slow adaptation after a step uses an additional stability condition at the set point; that condition is not assumed in this page's Setting. The model's equations for glucose and insulin are those of a classical beta-cell mass model; its growth equation forces $h(G)=0$ at every positive steady state. Dynamical compensation is the output-response property stated here. The simplest instance, $\dot y=u_0+u-s\,x\,y$, $\dot x=pZy-x$, $\dot Z=Z(y-y_0)$, is compensated by the scaling $\hat x=sx$, $\hat Z=psZ$.

## Depends on

- [Dynamical compensation](dynamical-compensation.md)

## Proof depends on

- [Equivariance implies dynamical compensation](equivariance-implies-dynamical-compensation.md)

## Expansion

Take the reference parameter $(1,1)$ and $\rho_p(x)=(p_1^{-1}x_1,\dots,p_1^{-1}x_n,\ p_1^{-1}p_2^{-1}x_{n+1},\ x_{n+2})$, a linear map of $X$ onto itself with Jacobian $\operatorname{diag}(p_1^{-1},\dots,p_1^{-1},p_1^{-1}p_2^{-1},1)$. The equation for $x_1$ requires $g(p_1^{-1}x_{n+1},x_{n+2})=p_1^{-1}g(x_{n+1},x_{n+2})$, which is the homogeneity of $g$; the others hold identically, because $\rho_p$ scales $x_2,\dots,x_n$ linearly, leaves the factor $\ell(x_{n+2})$ unchanged and $p_1\cdot p_1^{-1}x_i=x_i$ in $k$. The output $x_{n+2}$ is unchanged. An equivariance maps steady states for $u=0$ to steady states, so uniqueness gives $\rho_p(\xi_{(1,1)})=\xi_p$. Hence $\rho_p$ is an equivariance family and the statement follows.

## Sources

- E. D. Sontag, "Dynamic compensation, parameter identifiability, and equivariances", *PLOS Computational Biology* 13(4) (2017) e1005447, <https://doi.org/10.1371/journal.pcbi.1005447>; open-access published text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5398758/>, Results, "Examples from the paper [1]": Eqs (7a)–(7e), the state, input, output and parameter sets, the homogeneity property Eq (8), the uniqueness of the zero-input steady state, the equivariance $\rho_p$ and its verification, and the identification of the glucose example ($x_{n+1}$ beta cells, $x_1$ insulin, $y$ glucose); displays read in the article's MathML.
- O. Karin, A. Swisa, B. Glaser, Y. Dor and U. Alon, "Dynamical compensation in physiological circuits", *Molecular Systems Biology* 12(11) (2016), <https://doi.org/10.15252/msb.20167216>; open-access published text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5147051/>: Results, Eqs (1)–(6) (the simple circuit and its scaling), "Sufficient conditions for dynamical compensation", and Eqs (7)–(9) (the beta-cell–insulin–glucose model, $h(G_0)=0$ at the set point, and the factor $S_1/S_2$ of mass adaptation); displays read in the article's MathML. Its general sufficient-condition proof is in a supplementary appendix that was not read; the proof sketch above follows the second source.
