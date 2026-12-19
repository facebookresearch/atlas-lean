# Exponential relaxation of the two-reservoir contrast

In a closed pair of well-mixed reservoirs, the concentration difference decays at a rate set by both volumes. The final common concentration, when the barrier is permeable, is a volume-weighted mean, not generally the arithmetic mean.

Take the closed passive exchange model with fixed positive volumes $V_1,V_2$, constant conductance $G\ge0$ and nonnegative initial concentrations. For $t\ge0$, write $d(t)=c_1(t)-c_2(t)$, $k=G(1/V_1+1/V_2)$ and $\bar c=(V_1c_1(0)+V_2c_2(0))/(V_1+V_2)$. Then

$$
d(t)=d(0)e^{-kt},\qquad c_1(t)=\bar c+\frac{V_2}{V_1+V_2}d(t),\qquad c_2(t)=\bar c-\frac{V_1}{V_1+V_2}d(t).
$$

Subtracting the two concentration balances gives $d'=-kd$, so the derivative of $e^{ks}d(s)$ is zero at every $s>0$. For each $t>0$ this function is continuous on $[0,t]$, at zero because of the right derivative there, so the mean value theorem makes it constant on $[0,t]$. For the total amount, put $N_i=V_ic_i$. The balances become those of the two-compartment amount budget with no input or elimination and exchange rate constants $k_{12}=G/V_1$ and $k_{21}=G/V_2$, so $k=k_{12}+k_{21}$. For $t>0$ and $0<\varepsilon<t$, the budget applied on $[0,t-\varepsilon]$ to the amounts shifted by $\varepsilon$, which have two-sided derivatives there, gives the same total $N_1+N_2$ at $\varepsilon$ and at $t$. The right derivatives at zero make the total right-continuous at zero, so letting $\varepsilon\to0$ gives $V_1c_1(t)+V_2c_2(t)=(V_1+V_2)\bar c$. Solving these two linear equations gives the displayed pair. Conversely the pair has the prescribed initial values and satisfies both balances. Each concentration lies between its starting value and $\bar c$, so it remains nonnegative.

For $G>0$, both concentrations approach $\bar c$. If $d(0)\ne0$, its sign persists at every finite time. If $d(0)=0$, both concentrations stay equal for every $G$. If $G=0$, they each stay at their own initial value, even when these differ. When the volumes differ, the smaller reservoir undergoes the larger absolute concentration change whenever there is nonzero transfer; equal volumes give equal changes.

## Depends on

- [Closed passive tracer exchange](closed-two-reservoir-passive-tracer-exchange.md)

## Proof depends on

- [Closed passive tracer exchange](closed-two-reservoir-passive-tracer-exchange.md)
- [Two-compartment amount budget](../../pharmacokinetics/compartmental-models/two-compartment-pharmacokinetics/two-compartment-budget.md)
- [A decaying exponential tends to zero](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- Wright State University, [BME 422 Engineering Biophysics, lectures 3–4](http://cecs.wright.edu/~dkender/bme422/Lecture_34Spring2012.pdf), “Two Compartment (Closed System Example)”: the relaxation exponent in amount variables is the sum of the two exchange rate constants. Here those constants are $G/V_1$ and $G/V_2$.
- York University, [BPHS 4080, winter 2020, problems 1 and 3](https://www.yorku.ca/professor/cberge/wp-content/uploads/sites/754/2023/02/4080W20HW2SOLS.pdf): unequal-volume concentration changes, conserved amount and a worked exponential example.
