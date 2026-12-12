# Samuelson's Biological Interest Rate Theorem

Samuelson (1958) showed that in an economy of overlapping generations, the stationary allocation that is best for every generation carries an interest rate equal to the rate of population growth, the "biological" interest rate. When the market left to itself settles on a lower interest rate, a social contrivance such as fiat money moves the economy to that allocation and makes every generation, including the first old, better off.

## Statement

Work in the [Samuelson Consumption-Loan Economy](samuelson-consumption-loan-olg-economy.md) with population growth rate $n$ and endowment $e = (e_1, e_2)$ with $e_1, e_2 > 0$, and assume the marginal utilities are positive, $u_1, u_2 > 0$. Stationary feasibility includes date $1$: the initial old consume the same $c_2$ as every later old generation, so the date-$1$ feasibility condition reduces to the stationary one.

1. **Golden rule.** A stationary feasible allocation $c^* = (c_1^*, c_2^*)$ with $c^* \gg 0$ maximizes $u$ among stationary feasible allocations if and only if the feasibility constraint binds and

    $$
    \frac{u_1(c_1^*, c_2^*)}{u_2(c_1^*, c_2^*)} = 1 + n,
    $$

    that is, the implied interest rate equals the population growth rate.

2. **Money.** Suppose the autarkic interest factor is below the biological one, $u_1(e) / u_2(e) < 1 + n$, and the golden-rule allocation $c^*$ of part 1 exists. Then the price levels

    $$
    P_t = \frac{M}{N_t \, (e_1 - c_1^*)}, \quad t \ge 1,
    $$

    form a monetary equilibrium in which money earns real return $P_t / P_{t+1} = 1 + n$, every generation $t \ge 1$ consumes $c^*$ and the initial old consume $c_2^*$. This equilibrium is a Pareto improvement on autarky: the initial old and every later generation are strictly better off.

## Depends on

- [Samuelson Consumption-Loan Economy](samuelson-consumption-loan-olg-economy.md)

## Proof depends on

- [Karush–Kuhn–Tucker Conditions](../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Expansion

1. **Golden rule.** Maximize $u(c_1, c_2)$ subject to the stationary feasibility constraint. Since $u$ is strictly increasing the constraint binds, and the Karush–Kuhn–Tucker conditions at an interior point give $u_1 / u_2 = 1 + n$; strict quasi-concavity makes these conditions sufficient.
2. **Saving at the biological rate.** Along the budget line $c_1 + c_2 / (1 + n) = e_1 + e_2 / (1 + n)$, the condition $u_1(e) / u_2(e) < 1 + n$ and strict quasi-concavity force the maximizer $c^*$ to satisfy $c_1^* < e_1$, so real balances $e_1 - c_1^*$ are positive.
3. **Equilibrium.** With $P_t / P_{t+1} = 1 + n$, each young individual's problem is exactly the golden-rule problem of part 1, so the young choose $c^*$; the stated $P_t$ clears the money market, and the initial old consume $e_2 + M / (N_0 P_1) = e_2 + (1 + n)(e_1 - c_1^*) = c_2^*$.
4. **Pareto improvement.** The initial old gain because $c_2^* > e_2$, and every later generation gains because $c^*$ is the unique maximizer on a budget set that contains $e$ and $c^* \ne e$.

## Sources

- Paul A. Samuelson, "An Exact Consumption-Loan Model of Interest with or without the Social Contrivance of Money", *Journal of Political Economy* 66(6):467–482, 1958, [doi:10.1086/258100](https://doi.org/10.1086/258100).
