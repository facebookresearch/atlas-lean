# Loo-Riegelman absorption method for two-compartment disposition

Loo and Riegelman extended the Wagner-Nelson method to two-compartment disposition: with micro-constants known from intravenous data, the amount absorbed by time $t$ follows from the plasma curve through an explicit convolution for the peripheral compartment.

Let disposition be linear two-compartment with central volume $V_c>0$ and rate constants $k_{12},k_{21},k_{10}>0$, with input only into the central compartment, zero initial amounts, and plasma concentration $C$ continuous and integrable on $[0,\infty)$ with $C(t)\to0$. Let $X_A(t)$ be the amount absorbed by time $t$.

**Theorem (Loo and Riegelman, 1968).** Under the hypotheses above the peripheral amount is $X_p(t)=V_ck_{12}\int_0^tC(s)e^{-k_{21}(t-s)}ds$ and, for all $t\ge0$,

$$
\frac{X_A(t)}{V_c}=C(t)+k_{10}\int_0^tC(s)\,ds+k_{12}\int_0^tC(s)\,e^{-k_{21}(t-s)}\,ds ,
$$

with total $X_A(\infty)=V_ck_{10}\int_0^\infty C$. If $\int_0^\infty C>0$, the fraction absorbed $X_A(t)/X_A(\infty)$ is nondecreasing from $0$ to $1$.

## Depends on

None.

## Proof depends on

- [Wagner-Nelson fraction-absorbed theorem](wagner-nelson-fraction-absorbed.md)
- [Two-compartment mass budget](../../two-compartment-pharmacokinetics/two-compartment-budget.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-compartment mass balance with arbitrary input into the central compartment
2. Variation-of-constants solution for the peripheral amount in terms of the plasma concentration
3. Amount absorbed for every admissible input and the normalized fraction absorbed when the absorbed dose is positive

## Sources

- [J. C. K. Loo and S. Riegelman, *New method for calculating the intrinsic absorption rate of drugs*, J. Pharm. Sci. 57 (1968), 918-928](https://doi.org/10.1002/jps.2600570602)
