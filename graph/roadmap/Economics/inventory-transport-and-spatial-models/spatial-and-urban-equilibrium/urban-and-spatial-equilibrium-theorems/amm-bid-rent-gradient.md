# Alonso–Muth–Mills bid-rent gradient

In the monocentric city, the equilibrium land rent falls with distance at the rate given by the Muth condition, marginal commuting cost divided by lot size, and it is convex in distance when commuting cost is convex.

**Setting.** Take the monocentric city model with $T$ differentiable and $T'(x)>0$ for $x>0$, and assume the bid rent $\psi(x,u)$ and bid-max lot size $s(x,u)$ are differentiable in $x$ on $(0,x_f)$. Fix the equilibrium utility $u^*$, so that $R(x)=\psi(x,u^*)$ and $s(x)=s(x,u^*)$ on $[0,x_f]$.

**Theorem (Alonso 1964; Muth 1969).** For every $x\in(0,x_f)$,

$$
s(x)\,R'(x)=-T'(x),
$$

so $R$ is strictly decreasing on $[0,x_f]$. Moreover $s$ is nondecreasing in $x$. When $T$ and $R$ are twice differentiable,

$$
R''(x)=-\frac{T''(x)}{s(x)}+\frac{T'(x)\,s'(x)}{s(x)^2}.
$$

Consequently $R''(x)\ge0$ exactly when $T'(x)s'(x)\ge T''(x)s(x)$. In particular the rent curve is convex with linear commuting cost, and is strictly convex at points where $s'(x)>0$ in that linear case.

**Proof sketch.** The envelope theorem applied to $\psi(x,u)=\max_{s>0}(Y-T(x)-Z(s,u))/s$ gives $\psi_x=-T'(x)/s(x,u)$. The bid-max lot size equals the compensated land demand at rent $R(x)$ and utility $u^*$, which is nonincreasing in the rent; since $R$ decreases in $x$, $s$ is nondecreasing. Differentiating the Muth condition yields the second derivative.

## Depends on

- [Monocentric city model](monocentric-city-model.md)

## Proof depends on

- [Monocentric city model](monocentric-city-model.md)

## Sources

- Alonso, W. (1964). Location and Land Use: Toward a General Theory of Land Rent. Harvard University Press. [doi:10.4159/harvard.9780674730854](https://doi.org/10.4159/harvard.9780674730854)
- Muth, R. F. (1969). Cities and Housing: The Spatial Pattern of Urban Residential Land Use. University of Chicago Press. Related record: [review of Muth (1969) in Recherches économiques de Louvain 37 (1971), 591–592](https://doi.org/10.1017/s0770451800027500)
- Fujita, M. (1989). Urban Economic Theory: Land Use and City Size. Cambridge University Press. [doi:10.1017/cbo9780511625862](https://doi.org/10.1017/cbo9780511625862)
