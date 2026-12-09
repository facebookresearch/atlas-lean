# Exponential collapse and antipodal instability for two-token self-attention

Under identity-value continuous-time self-attention at any $\beta > 0$, any two non-antipodal unit tokens collapse exponentially to a single limit point on $\mathbb{S}^{d-1}$.

Let $d \ge 2$ and $\beta > 0$, and let $(x_1(t), x_2(t)) \in (\mathbb{S}^{d-1})^2$ solve the identity-value continuous-time self-attention ODE. If $\langle x_1(0), x_2(0) \rangle > -1$, then both initial tokens lie in the open hemisphere centered at their unit midpoint $w = (x_1(0) + x_2(0)) / \|x_1(0) + x_2(0)\|_2$, and by Lemma 6.4 of Geshkovski et al. (2025) there exist $x^* \in \mathbb{S}^{d-1}$ and constants $C, \lambda > 0$ such that

$$
\|x_i(t) - x^*\|_2 \le C e^{-\lambda t} \qquad \text{for } i \in \{1, 2\} \text{ and all } t \ge 0.
$$

## Depends on

- [Exact inner-product ODE for two-token spherical self-attention](two-token-inner-product-ode.md)
- [Open-hemisphere invariance and exponential clustering for spherical self-attention](open-hemisphere-exponential-clustering.md)

## Proof depends on

- [Exact inner-product ODE for two-token spherical self-attention](two-token-inner-product-ode.md)
- [Open-hemisphere invariance and exponential clustering for spherical self-attention](open-hemisphere-exponential-clustering.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 6, Lemma 6.4 ($n = 2$). <https://doi.org/10.1090/bull/1863>
