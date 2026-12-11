# At most one positive steady state of the n-site futile cycle when the enzymes are in excess

Let $n \ge 1$, and consider the $n$-site sequential distributive phosphorylation–dephosphorylation cycle with mass-action kinetics, its $6n$ [rate constants](futile-cycle-steady-states/rates.md) $\kappa$ and, for totals $\mathcal C = (E_{tot}, F_{tot}, S_{tot})$ of kinase, phosphatase and substrate, its set of [positive steady states with totals $\mathcal C$](futile-cycle-steady-states/positive-steady-states.md). Write $K_{M_i} = (k_{\mathrm{cat}_i} + k_{\mathrm{off}_i})/k_{\mathrm{on}_i}$, $L_{M_i} = (l_{\mathrm{cat}_i} + l_{\mathrm{off}_i})/l_{\mathrm{on}_i}$, $\lambda_i = k_{\mathrm{cat}_i}L_{M_i}/(K_{M_i}l_{\mathrm{cat}_i})$, $\varphi_1^\kappa(u) = \sum_{i=0}^{n-1}\frac{\lambda_0\cdots\lambda_{i-1}}{K_{M_i}}u^i$ and $\varphi_2^\kappa(u) = \sum_{i=1}^{n}\frac{\lambda_0\cdots\lambda_{i-1}}{L_{M_{i-1}}}u^i$, with empty products equal to $1$. Then for each $\gamma > 0$ and positive rate constants $\kappa$ with $\varphi_1^\kappa(\gamma) \ne \varphi_2^\kappa(\gamma)$, and each $E_{tot} > 0$, there is $\varepsilon_3 > 0$ such that for all positive $F_{tot}$, $S_{tot}$ with $F_{tot} = E_{tot}/\gamma > S_{tot}/(\varepsilon_3\gamma)$, the cycle with rate constants $\kappa$ has at most one positive steady state with totals $\mathcal C$.

## Remarks

Wang and Sontag (Theorem 5, with equations (6)–(7) for $\lambda_i$, $\varphi_1^\kappa$ and $\varphi_2^\kappa$) state it for the regime where the enzymes greatly exceed the substrate. Their proof uses their Lemma 3 (Section 4.3), that the roots of a monic complex polynomial, counted with multiplicity, depend continuously on its coefficients: the [continuity of the roots of a polynomial in its coefficients](../../../../Analysis/complex-analysis/zeros-of-polynomials/roots-of-a-polynomial-depend-continuously-on-its-coefficients.md). The source writes $\kappa \in \mathbb R_+^{6n-6}$; it lists $6n$ constants (six groups of $n$), so $6n$ is meant (our note).

## Depends on

- [Rates](futile-cycle-steady-states/rates.md)
- [Positive Steady States](futile-cycle-steady-states/positive-steady-states.md)

## Proof depends on

- [Roots of a polynomial depend continuously on its coefficients](../../../../Analysis/complex-analysis/zeros-of-polynomials/roots-of-a-polynomial-depend-continuously-on-its-coefficients.md)

## Sources

- L. Wang and E. D. Sontag, On the number of steady states in a multiple futile cycle, J. Math. Biol. 57 (2008), 29–52, Theorem 5 and equations (6)–(7); theorem and equation numbers as in the arXiv version, arXiv:0704.0036v2. <https://arxiv.org/abs/0704.0036>
