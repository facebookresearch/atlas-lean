# Fages-Le Guludec-Bournez-Pouly theorem: continuous chemical reaction networks are strongly Turing complete

Mass-action chemical reaction networks with continuous concentrations can compute every computable real function in the sense of computable analysis, so continuous chemistry is strongly Turing complete.

Let a continuous chemical reaction network with mass-action kinetics have species $Y_1,\dots,Y_n$, an input concentration $x$ placed in the initial state, and two designated output species whose concentration difference is read as the output. Say that the network computes $f:[a,b]\to\mathbb R$ if for every $x\in[a,b]$ the output difference $z(t)$ converges to $f(x)$ as $t\to\infty$ with a computable modulus of convergence and all concentrations stay bounded on each finite time interval.

**Theorem (Fages, Le Guludec, Bournez and Pouly, 2017).** Under the hypotheses above, every function $f:[a,b]\to\mathbb R$ that is computable in the sense of computable analysis is computed by some elementary mass-action reaction network:

$$
\forall x\in[a,b]:\quad |z(t)-f(x)|\le e^{-\mu}\ \text{whenever}\ t\ge\Omega(x,\mu),\quad \Omega\ \text{computable}.
$$

The proof starts from the characterization of computable real functions as limits of solutions of polynomial initial value problems with computable rational coefficients and encodes signed variables as differences of two nonnegative concentrations (dual-rail encoding).

## Depends on

None.

## Proof depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Computable analysis and computation by polynomial initial value problems.
2. Dual-rail encoding of polynomial ODEs as mass-action reaction networks with nonnegative concentrations.
3. Error control of the encoded system on compact time intervals.
4. Strong Turing completeness statement with computable convergence modulus.

## Sources

- [F. Fages, G. Le Guludec, O. Bournez and A. Pouly, *Strong Turing completeness of continuous chemical reaction networks and compilation of mixed analog-digital programs*, Computational Methods in Systems Biology (CMSB 2017), LNCS 10545 (2017), 108-127.](https://doi.org/10.1007/978-3-319-67471-1_7)
