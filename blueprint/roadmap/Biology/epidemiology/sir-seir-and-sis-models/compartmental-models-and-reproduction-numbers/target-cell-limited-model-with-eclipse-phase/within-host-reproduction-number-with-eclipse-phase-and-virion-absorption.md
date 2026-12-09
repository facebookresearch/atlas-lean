# Within-host reproduction number with eclipse phase and virion absorption

Let $\beta, k, \delta, p, c > 0$ be the infection rate constant, the eclipse exit rate, the
infected-cell death rate, the virion production rate per productive cell and the virion clearance
rate, and let $T_0 \ge 0$. On states $(T, I_1, I_2, V)$ (uninfected target cells, infected cells in
the eclipse phase, productively infected cells, free virus), with no target-cell proliferation or
natural death, consider the vector field

$$
\frac{dT}{dt} = -\beta V T, \qquad
\frac{dI_1}{dt} = \beta V T - k I_1, \qquad
\frac{dI_2}{dt} = k I_1 - \delta I_2, \qquad
\frac{dV}{dt} = p I_2 - c V - \beta V T .
$$

1. The infection-free state $(T_0, 0, 0, 0)$ is an equilibrium, and the derivative of the vector
   field there is the matrix $J$ with rows $(0, 0, 0, -\beta T_0)$, $(0, -k, 0, \beta T_0)$,
   $(0, k, -\delta, 0)$ and $(0, 0, p, -(c + \beta T_0))$.
2. In infected coordinates $(I_1, I_2, V)$, let $\mathcal F$ be the new-infection matrix, whose only
   nonzero entry is $\beta T_0$ (row $I_1$, column $V$), and $\mathcal V$ the transfer matrix, with
   rows $(k, 0, 0)$, $(-k, \delta, 0)$ and $(0, -p, c + \beta T_0)$ (virion production is a
   transfer). The cell-based next-generation reproduction number, the spectral radius of
   $\mathcal F \mathcal V^{-1}$, is

    $$R_0 = \frac{p\,\beta\, T_0}{\delta\,(c + \beta T_0)} .$$

3. $J$ has a positive real eigenvalue if and only if $R_0 > 1$.
4. For every $\varepsilon \in [0,1]$, replacing $p$ by $(1-\varepsilon)p$ (an antiviral that blocks
   virion production with effectiveness $\varepsilon$) replaces $R_0$ by $(1-\varepsilon)R_0$.

## Remarks

The source's claims beyond the statement above. Gonçalves et al. (2020), Methods, "Model": "Based
on this model, the basic reproduction number, …, the average number of cells infected by a single
infected cell at the beginning of the infection, is" (symbol elided: $R_0$; citation numbers omitted) $R_0 = p\beta T_0/(\delta(c+\beta T_0))$
(Eq. 2).

## Expansion

Statement prerequisites:

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Unstable mode of the infected subsystem exactly when $R_0 > 1$](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/exists-re-pos-iff-one-lt-r0.md)

## Sources

- A. Gonçalves, J. Bertrand, R. Ke, E. Comets, X. de Lamballerie, D. Malvy, A. Pizzorno,
  O. Terrier, M. Rosa Calatrava, F. Mentré, et al., "Timing of antiviral treatment initiation is
  critical to reduce SARS-CoV-2 viral load", CPT: Pharmacometrics & Systems Pharmacology 9 (2020),
  Methods, "Model" (Eqs. 1-2) and "Predicting the effects of
  treatment", <https://doi.org/10.1002/psp4.12543> (PMC7323384).
