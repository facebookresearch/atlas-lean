# Expanding-varieties R&D economy

In an expanding-varieties economy, final output combines a growing range of differentiated intermediate goods, each sold by a patent-holding monopolist, while a research sector invents new varieties; long-run growth is the growth of the variety count.

**Setting.** Time is continuous, $t\ge0$. The economy has a fixed stock $H>0$ of human capital (or research-capable labor), split as $H=H_{Y,t}+H_{A,t}$ with $H_{Y,t},H_{A,t}\ge0$, a fixed labor input $L>0$, and parameters $\alpha,\beta>0$ with $\alpha+\beta<1$.

**Definition (Expanding-varieties R&D economy).** Varieties $i\in[0,A_t]$ exist at date $t$, with $A_0>0$. Final output is

$$
Y_t=H_{Y,t}^{\alpha}L^{\beta}\int_0^{A_t}x_t(i)^{1-\alpha-\beta}\,di,
$$

where $x_t(i)\ge0$ is the input of variety $i$. Each variety is produced by one monopolist holding a perpetual patent, using $\eta>0$ units of forgone final output (capital) per unit. New varieties are produced by research,

$$
\dot A_t=\delta H_{A,t}A_t,\qquad \delta>0.
$$

A representative household maximizes $\int_0^\infty e^{-\rho t}\frac{c_t^{1-\sigma}-1}{1-\sigma}\,dt$ with $\rho>0$, $\sigma>0$ (read as $\log c_t$ at $\sigma=1$). In equilibrium, monopolists maximize profit given inverse demand, free entry into research equates the patent value to research cost whenever $H_{A,t}>0$, and the household Euler equation $\dot c_t/c_t=(r_t-\rho)/\sigma$ holds. A balanced growth path is an equilibrium on which $H_{Y,t}$ and $H_{A,t}$ are constant and $A_t$, $Y_t$ and $c_t$ grow at one common constant rate $g$.

**Conventions.** In the semi-endogenous variant the research input is labor $L_{A,t}$ and ideas evolve as $\dot A_t=\delta L_{A,t}^{\lambda}A_t^{\phi}$ with $0<\lambda\le1$ and $\phi<1$; the Romer case is $\lambda=\phi=1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Romer, Endogenous technological change, Journal of Political Economy 98 (1990)](https://doi.org/10.1086/261725)
- [Jones, R&D-based models of economic growth, Journal of Political Economy 103 (1995)](https://doi.org/10.1086/262002)
