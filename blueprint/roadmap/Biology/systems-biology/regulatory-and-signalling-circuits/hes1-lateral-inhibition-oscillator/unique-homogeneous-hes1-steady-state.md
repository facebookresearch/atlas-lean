# Unique homogeneous Hes1 steady state

This page concerns stationary states in which every cell of a Hes1/Notch/Delta/Ngn2 tissue model has the same state. It asks whether the reduced two-variable cell model has such a homogeneous stationary point, how many there are, and how that point relates to the full five-variable model.

**Full model.** Each cell carries the concentrations $D$ (Delta-like-1), $N$ (Notch), $M$ (Hes1 mRNA), $P$ (Hes1 protein) and $n$ (Ngn2), which evolve by

$$
\dot D = \alpha_D n - \mu_D D,\quad \dot N = \alpha_N \langle D_{\mathrm{in}}\rangle - \mu_N N,\quad \dot M = \frac{\alpha_M N}{1 + (P/K_M)^k} - \mu_M M,\quad \dot P = \alpha_P M - \mu_P P,\quad \dot n = \frac{\alpha_n}{1 + (P/K_n)^h} - \mu_n n,
$$

where $\alpha_i > 0$ are production rates, $\mu_i > 0$ are degradation rates, $K_M, K_n > 0$ are Hill dissociation constants, $k, h$ are Hill exponents, and $\langle D_{\mathrm{in}}\rangle = \sum_i w_i D_i$ is the weighted mean Delta signal that a cell receives from its neighbouring cells $i$, with weights $w_i$ summing to one. This is the five-variable system.

**Reduced model.** After quasi-steady-state reduction of the five-variable Hes1/Notch/Delta/Ngn2 cell model, each cell carries a Hes1-type variable $x$ and a Delta-type signal $y$, coupled to neighbours through the mean incoming signal $\langle y_{\mathrm{in}}\rangle$:

$$
\dot x = \frac{\langle y_{\mathrm{in}}\rangle}{a + x^k} - x =: \langle y_{\mathrm{in}}\rangle f(x) - x, \qquad \dot y = v\Bigl(\frac{1}{1 + bx^h} - y\Bigr) =: v\bigl(g(x) - y\bigr),
$$

with $a, b, v > 0$ and Hill exponents $k, h \ge 1$. Thus $f(x) = 1/(a + x^k)$ and $g(x) = 1/(1 + bx^h)$.

**Homogeneous problem.** "Homogeneous" means that all cells have identical states. Then the incoming signal equals the cell's own signal, $\langle y_{\mathrm{in}}\rangle = y$, and a stationary point of the homogeneous problem is a value $x$ with $y = g(x)$ and $x = f(x)\,g(x)$. Below, $\bar x_0$ denotes this stationary point. A homogeneous steady state of the full system is a time-independent solution of the five-variable system in which all cells have identical states.

**Proposition.** The homogeneous problem has a unique stationary point $\bar x_0 \in (0,1)$, which is also the unique homogeneous steady state of the full five-variable system.

## Expansion

At the homogeneous state $\bar y = g(\bar x_0)$ and $\bar y f(\bar x_0) = \bar x_0$.

## Sources

- G. Menz, S. Engblom, "Modelling Population-Level Hes1 Dynamics: Insights from a Multi-Framework Approach", *Bulletin of Mathematical Biology* 87(6) (2025), 74, proposition on the unique homogeneous stationary point (prop:hom_exists) in the stability appendix, <https://doi.org/10.1007/s11538-025-01447-9> (preprint arXiv:2411.09721).
