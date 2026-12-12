# Rubinstein aggregation theorem

If investors with homogeneous beliefs have utilities with linear risk tolerance and a common slope, equilibrium state prices coincide with those of a single representative investor holding aggregate wealth, whose risk tolerance is the sum of individual risk tolerances.

**Setting.** A one-period exchange economy with finitely many states $\omega$, each with probability $p_\omega>0$, and complete markets in Arrow securities. Investors $k=1,\dots,K$ have state-independent utilities $u_k$ of date-one consumption, strictly increasing and strictly concave, with linear risk tolerance

$$
-\frac{u_k'(c)}{u_k''(c)}=a_k+bc\qquad\text{on }\{c:\ a_k+bc>0\},
$$

with individual $a_k$ and a common slope $b$, and endowments whose sum is aggregate consumption $C_\omega$ with $\sum_ka_k+bC_\omega>0$ in every state.

**Theorem (Rubinstein 1974).** In any interior competitive equilibrium, state prices $q_\omega$ satisfy

$$
q_\omega=\lambda\,p_\omega\,U'(C_\omega)
$$

for a constant $\lambda>0$, where $U$ is a utility with risk tolerance $-U'(c)/U''(c)=\sum_ka_k+bc$; equivalently the [stochastic discount factor](stochastic-discount-factor.md) is proportional to $U'(C)$ and prices are those of a representative investor endowed with aggregate consumption.

## Expansion

- First-order conditions give $u_k'(c_{k,\omega})=\lambda_kq_\omega/p_\omega$ for every state, so individual consumptions are functions of the state-price density.
- Linear risk tolerance with common slope makes the inverse marginal utilities affine in a common transformation of the state-price density, so optimal sharing rules are affine in aggregate consumption.
- Summing the sharing rules and inverting identifies the state-price density with marginal utility of the aggregate investor whose risk tolerance is $\sum_ka_k+bc$.

## Depends on

- [Stochastic discount factor](stochastic-discount-factor.md)

## Proof depends on

- [Cass-Stiglitz preference characterization of two-fund separation](cass-stiglitz-two-fund-separation.md)
- [Stochastic discount factor](stochastic-discount-factor.md)

## Sources

- [Rubinstein, An aggregation theorem for securities markets (1974)](https://doi.org/10.1016/0304-405x(74)90019-1)
