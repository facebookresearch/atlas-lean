# Multisector economy with different TFP growth rates

There are $m$ sectors; sectors $1, \dots, m - 1$ produce consumption goods and sector $m$ (manufacturing) produces a consumption
good and the capital stock. A planner maximizes $\int_0^\infty e^{-\rho t}v(c_1, \dots, c_m)\,dt$, $\rho > 0$, subject to
$\sum_i n_i = 1$, $\sum_i n_i k_i = k$, $c_i = F^i(n_i k_i, n_i)$ for $i \ne m$ and
$\dot k = F^m(n_m k_m, n_m) - c_m - (\delta + \nu)k$, where $n_i$ are employment shares, $k_i$ sectoral capital–labour ratios, $k$
the aggregate ratio, $\nu$ the labour-force growth rate and $\delta > 0$ depreciation. Production functions are identical up to
TFP, $F^i = A_iF(n_ik_i, n_i)$ with $\dot A_i/A_i = \gamma_i$, where $F$ has constant returns, positive and diminishing returns
and satisfies the Inada conditions; and

$$v = \frac{\phi^{1-\theta} - 1}{1 - \theta},\qquad \phi = \Bigl(\sum_{i=1}^m \omega_i c_i^{(\varepsilon-1)/\varepsilon}\Bigr)^{\varepsilon/(\varepsilon-1)},\qquad \theta, \varepsilon, \omega_i > 0,\ \sum_i\omega_i = 1 ,$$

with the limiting cases of the source: $v = \ln\phi$ if $\theta = 1$, and $\ln\phi = \sum_{i=1}^m \omega_i\ln c_i$ if $\varepsilon = 1$.
In the decentralized economy $p_i$ is the price of good $i$. Static efficiency gives $k_i = k$ and $p_i/p_m = A_m/A_i$: writing $f(k) = F(k, 1)$,
every sector with positive employment (all of them, since every $\omega_i > 0$ and the Inada conditions make each good used) equates the marginal
rate of technical substitution $F_N/F_K = (f(k_i) - k_if'(k_i))/f'(k_i)$ across sectors, and this ratio is strictly increasing in $k_i$ (its
derivative is $-f(k_i)f''(k_i)/f'(k_i)^2 > 0$), so all $k_i$ are equal, and $\sum_i n_ik_i = k$ makes them equal to $k$; equal value marginal products of
capital, $p_iA_if'(k) = p_mA_mf'(k)$, then give $p_i/p_m = A_m/A_i$. Aggregate
consumption and output in manufacturing units are $c = \sum_i (p_i/p_m)c_i$ and $y = \sum_i (p_i/p_m)F^i = A_mF(k, 1)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. R. Ngai and C. A. Pissarides, "Structural change in a multisector model of growth", *American Economic Review* 97(1):429–443, 2007, <https://doi.org/10.1257/000282807780323460>, Section 1: equations (1)–(12).
