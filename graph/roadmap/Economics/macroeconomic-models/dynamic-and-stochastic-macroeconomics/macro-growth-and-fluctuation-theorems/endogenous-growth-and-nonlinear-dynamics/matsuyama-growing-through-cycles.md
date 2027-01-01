# Matsuyama growing through cycles

When monopoly rents on new varieties last only one period, capital accumulation and innovation alternate: the economy follows a piecewise map with a Solow regime and a Romer regime, and for strong enough innovation responses the balanced path is unstable and growth proceeds through endogenous cycles.

**Setting.** Consider an expanding-varieties economy in discrete time in which each new variety earns monopoly rents for one period and is then supplied competitively, with saving out of income at a constant rate. Normalized capital $k_t>0$ (capital relative to the stock of competitive varieties) evolves as

$$
k_{t+1}=\Phi(k_t)=\begin{cases}Gk_t,& 0<k_t\le1,\\ \dfrac{Gk_t}{1+\theta(k_t-1)},& k_t\ge1,\end{cases}
$$

with constants $G>1$ and $\theta>0$ determined by technology and saving. No innovation occurs when $k_t\le1$ (Solow regime) and innovation occurs when $k_t>1$ (Romer regime).

**Theorem (Matsuyama 1999).** The map $\Phi$ has a unique positive fixed point $k^*=1+(G-1)/\theta$, with $\Phi'(k^*)=(1-\theta)/G$. The balanced growth path $k^*$ is locally asymptotically stable if $\theta<G+1$ and unstable if $\theta>G+1$. If $\theta>G+1$, then no trajectory with $k_0\ne k^*$ that avoids the countable set of preimages of $k^*$ converges to $k^*$, and $\Phi$ has a period-two cycle, so the economy fluctuates endogenously between phases of accumulation and innovation.

## Depends on

- [Expanding-varieties R&D economy](expanding-varieties-r-and-d-economy.md)

## Proof depends on

None.

## Expansion

- Derive the regimes: when $k_t\le1$ entry is unprofitable and capital grows by the factor $G$; when $k_t>1$ free entry absorbs capital into new varieties, which yields the second branch.
- Solve $\Phi(k)=k$ on $k\ge1$ to get $k^*$, and differentiate the Romer branch to get $\Phi'(k^*)=(1-\theta)/G$, whose absolute value exceeds one iff $\theta>G+1$.
- For $\theta>G+1$ the map is unimodal on an invariant interval $[\Phi^2(\hat k),\Phi(\hat k)]$ with $\hat k=1$; since $\Phi^2(k)-k$ is positive just above $k^*$ and nonpositive at the right endpoint, the intermediate value theorem gives a period-two point.

## Sources

- [Matsuyama, Growing through cycles, Econometrica 67 (1999)](https://doi.org/10.1111/1468-0262.00021)
