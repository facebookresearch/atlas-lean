# Mass conservation and implicit trajectory of batch Monod growth

In a closed batch culture obeying Monod kinetics with constant yield $Y > 0$, total substrate-equivalent mass $X(t) + Y S(t)$ is exactly conserved, biomass converges monotonically to $X_{\max} = X_0 + Y S_0$ as substrate vanishes, and the trajectory satisfies a closed-form logarithmic implicit equation.

**Setting.** Let $(X(t), S(t))$ solve the batch Monod ODE system $\dot{X} = \mu_{\max} S X / (K_S + S)$, $\dot{S} = -Y^{-1} \dot{X}$ with positive parameters $\mu_{\max}, K_S, Y > 0$ and positive initial state $X(0) = X_0 > 0$, $S(0) = S_0 > 0$. Set the asymptotic biomass ceiling $X_{\max} = X_0 + Y S_0 > X_0$.

**Theorem (Batch Monod conservation and exact implicit solution).**

1. **Exact conservation and bounds:** For every $t \ge 0$, the unique global solution satisfies $X(t) + Y S(t) = X_{\max}$, with $X_0 \le X(t) < X_{\max}$ strictly increasing and $0 < S(t) = (X_{\max} - X(t)) / Y \le S_0$ strictly decreasing.
2. **Exact implicit trajectory:** For every $t \ge 0$, $X(t) \in [X_0, X_{\max})$ is uniquely determined by

$$\frac{X_{\max} + Y K_S}{X_{\max}} \ln\!\left(\frac{X(t)}{X_0}\right) - \frac{Y K_S}{X_{\max}} \ln\!\left(\frac{X_{\max} - X(t)}{X_{\max} - X_0}\right) = \mu_{\max}\, t.$$

3. **Asymptotic exhaustion:** $\lim_{t \to \infty} X(t) = X_{\max}$ and $\lim_{t \to \infty} S(t) = 0$.

## Depends on

- [Monod growth kinetics and batch-culture yield model](monod-growth-and-yield-model.md)

## Proof depends on

- [Monod growth kinetics and batch-culture yield model](monod-growth-and-yield-model.md)

## Sources

- J. A. Robinson and J. M. Tiedje, "Nonlinear estimation of Monod growth kinetic parameters from a single substrate depletion curve", *Applied and Environmental Microbiology* 45(5) (1983), 1453–1458, Sec. "Theory", Eq. (2) (integrated batch Monod equation). <https://doi.org/10.1128/aem.45.5.1453-1458.1983>
- J. Monod, "The Growth of Bacterial Cultures", *Annual Review of Microbiology* 3 (1949), 371–394, Sec. "Quantitative Relationships". <https://doi.org/10.1146/annurev.mi.03.100149.002103>
