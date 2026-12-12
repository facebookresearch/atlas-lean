# Sabatier Volcano Optimality Theorem

If a catalytic cycle's activation rate grows and its desorption rate decays exponentially as binding strengthens, then both the bottleneck rate $\min(k_1,k_2)$ and the Langmuir steady-state turnover are strictly unimodal volcanoes in the binding energy, with explicit optima: the Sabatier principle.

Let $x\in\mathbb{R}$ be the adsorbate binding energy (more negative means stronger binding), $k_BT>0$, and fix constants $A_1,A_2>0$, slopes $\alpha,\beta>0$ and $E_1,E_2\in\mathbb{R}$. Define the activation and desorption rate constants

$$
k_1(x)=A_1\exp\Big(-\frac{E_1+\alpha x}{k_BT}\Big),\qquad k_2(x)=A_2\exp\Big(-\frac{E_2-\beta x}{k_BT}\Big),
$$

so $k_1$ is strictly decreasing and $k_2$ strictly increasing in $x$ (Brønsted–Evans–Polanyi linear barriers).

**(i) Bottleneck volcano.** Let $R(x)=\min(k_1(x),k_2(x))$ and

$$
x^*=\frac{E_2-E_1+k_BT\ln(A_1/A_2)}{\alpha+\beta},
$$

the unique solution of $k_1(x)=k_2(x)$. Then $R$ is strictly increasing on $(-\infty,x^*]$ and strictly decreasing on $[x^*,\infty)$, so $x^*$ is its unique maximizer, and $\ln R$ is piecewise linear with slope $\beta/k_BT$ for $x<x^*$ and $-\alpha/k_BT$ for $x>x^*$.

**(ii) Langmuir steady state.** For one intermediate with coverage $\theta$ obeying $d\theta/dt=k_1(1-\theta)-k_2\theta$, the steady state is $\theta_{ss}=k_1/(k_1+k_2)$ and the turnover is $r=k_2\theta_{ss}=k_1k_2/(k_1+k_2)$. Then $R/2\le r<R$ for all $x$, and $r$ has a unique maximizer

$$
x_r=x^*+\frac{k_BT}{\alpha+\beta}\ln\frac{\beta}{\alpha},
$$

being strictly increasing before and strictly decreasing after it; at $x_r$ the coverage is $\theta_{ss}=\alpha/(\alpha+\beta)\in(0,1)$, and $x_r=x^*$ exactly when $\alpha=\beta$.

## Context

The Sabatier principle says the best catalyst binds intermediates neither too strongly nor too weakly. With binding energies as descriptors and linear barrier relations, this becomes the volcano plot used to screen heterogeneous catalysts.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $\ln k_2-\ln k_1=(\alpha+\beta)(x-x^*)/k_BT$ is strictly increasing, $R=k_2$ left of $x^*$ and $R=k_1$ right of it, which gives (i). For (ii), $1/r=1/k_1+1/k_2$ is a sum of two exponentials of opposite slopes in $x$, hence strictly convex and coercive with a unique minimizer, characterized by $\alpha/k_1=\beta/k_2$, i.e. $k_2/k_1=\beta/\alpha$; substituting gives $x_r$ and the coverage. The bounds follow from $\max(k_1,k_2)\le k_1+k_2\le2\max(k_1,k_2)$. The prerequisites are monotonicity of exponentials, strict convexity of sums of exponentials, and the solution of the linear steady-state equation.

## Sources

- [A. J. Medford, A. Vojvodic, J. S. Hummelshøj, J. Voss, F. Abild-Pedersen, F. Studt, T. Bligaard, A. Nilsson, J. K. Nørskov, From the Sabatier principle to a predictive theory of transition-metal heterogeneous catalysis, J. Catal. 328 (2015) 36–42](https://doi.org/10.1016/j.jcat.2014.12.033)
