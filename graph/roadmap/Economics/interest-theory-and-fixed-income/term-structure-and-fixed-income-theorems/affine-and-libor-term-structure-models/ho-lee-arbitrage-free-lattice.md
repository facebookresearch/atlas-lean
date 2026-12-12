# Ho-Lee arbitrage-free binomial term structure

A recombining binomial lattice of entire discount functions that starts from the observed curve is arbitrage-free, with a constant implied probability, exactly when its up and down perturbation functions take the two-parameter Ho-Lee form.

**Setting.** Time is discrete, $n=0,1,2,\dots$; at node $(n,i)$, with $i$ up-moves, the discount function is $T\mapsto P^{(n)}_i(T)$, $T\in\{0,1,2,\dots\}$, $P^{(n)}_i(0)=1$, and $P^{(0)}_0$ is the observed curve. Moves are

$$
P^{(n+1)}_{i+1}(T)=\frac{P^{(n)}_i(T+1)}{P^{(n)}_i(1)}\,h(T),\qquad P^{(n+1)}_i(T)=\frac{P^{(n)}_i(T+1)}{P^{(n)}_i(1)}\,h^\ast(T),
$$

with positive perturbation functions $h,h^\ast$, $h(0)=h^\ast(0)=1$.

**Theorem (Ho and Lee 1986).** The lattice is arbitrage-free with a constant implied up-probability $\pi\in(0,1)$, that is $\pi h(T)+(1-\pi)h^\ast(T)=1$ for all $T$, and recombining (path independent) if and only if there is $\delta>0$ with

$$
h(T)=\frac{1}{\pi+(1-\pi)\delta^T},\qquad h^\ast(T)=\frac{\delta^T}{\pi+(1-\pi)\delta^T},\qquad T\ge0 .
$$

The lattice then fits the initial curve exactly by construction.

## Expansion

- With the one-period bond as numeraire, absence of arbitrage across all maturities at each node, with a node-independent $\pi$, is equivalent to $\pi h(T)+(1-\pi)h^\ast(T)=1$ for all $T$.
- Recombination of up-down and down-up paths gives $h(T+1)h^\ast(T)h^\ast(1)=h^\ast(T+1)h(T)h(1)$, so $h^\ast(T)/h(T)=\delta^T$ with $\delta=h^\ast(1)/h(1)$.
- Solving the two relations gives the stated form; conversely it satisfies both.

## Depends on

- [Zero-coupon bond price process](zero-coupon-bond-price-process.md)

## Proof depends on

None.

## Sources

- [T. S. Y. Ho and S.-B. Lee, Term structure movements and pricing interest rate contingent claims, Journal of Finance 41 (1986), 1011-1029](https://doi.org/10.1111/j.1540-6261.1986.tb02528.x)
