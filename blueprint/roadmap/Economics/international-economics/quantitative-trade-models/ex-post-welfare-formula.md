# Welfare changes from the domestic expenditure share

Let a [quantitative trade model](quantitative-trade-model.md) satisfy restrictions R1 (balanced trade), R2 (aggregate profits a constant share of revenues) and R3 (a CES import demand system with trade elasticity $\varepsilon < 0$), and fix a country $j$ and a foreign shock in country $j$. Real income is $W_j = y_j/P_j$, $\lambda_{jj} = X_{jj}/y_j$ is country $j$'s share of expenditure on domestic goods, and $\hat v = v'/v$.

*Path hypothesis (P), labeled.* There is a family $s \mapsto e(s)$, $s \in [0, 1]$, of equilibria with the following properties.

- Each $e(s)$ has the parameters of a foreign shock in country $j$ relative to the initial ones: $L_j$, $f_j$, $\tau_{jj}$ and $\xi_{jj}$ are unchanged, and the market structure is fixed.
- $e(0)$ is the initial equilibrium and $e(1)$ the new one.
- With country $j$'s labor as numeraire, every exogenous and endogenous variable is positive, finite and differentiable on $(0, 1)$, and $W_j$ and $\lambda_{jj}$ are continuous on $[0, 1]$. The endpoint $s = 1$ may have $\tau'_{ij} = +\infty$ for some $i \ne j$, reached as a limit.
- On $(0, 1)$ the reduced form (D-PC) (perfect competition) or (D-MC) together with $n \ge 3$ and $\partial\ln P_j/\partial\ln\tau_{i'j} \ne 0$ (monopolistic competition) holds, as in the [local price-index identity](local-price-index-identity.md).

**Theorem.** Under (P), $\hat W_j = \hat\lambda_{jj}^{1/\varepsilon}$.

**Proof.** By [home income and entry under balanced trade and constant profit shares](home-income-and-entry-under-r1-r2.md), applied at every $e(s)$ with $w_j = 1$: $Y_j(s) = Y_j(0)$, $N_j(s) = N_j(0)$, and $\ln W_j(s) = \ln Y_j(0) - \ln P_j(s)$. In particular $Y_j$ is constant along the path. So the [local price-index identity](local-price-index-identity.md) applies on $(0, 1)$ and gives $d\ln P_j = -\varepsilon^{-1}d\ln\lambda_{jj}$: by part 1 under perfect competition, and by part 3 with $d\ln N_j = 0$ under monopolistic competition. Hence $d\ln W_j = \varepsilon^{-1}d\ln\lambda_{jj}$ on $(0, 1)$, and [integrating the local welfare formula](integrating-the-local-welfare-formula.md) gives $W_j(1)/W_j(0) = (\lambda_{jj}(1)/\lambda_{jj}(0))^{1/\varepsilon}$.

## Depends on

- [Quantitative trade model (Arkolakis–Costinot–Rodríguez-Clare)](quantitative-trade-model.md)
- [Local price-index identity along a path of equilibria](local-price-index-identity.md)

## Proof depends on

- [Home income and entry under balanced trade and constant profit shares](home-income-and-entry-under-r1-r2.md)
- [Local price-index identity along a path of equilibria](local-price-index-identity.md)
- [Integrating the local welfare formula](integrating-the-local-welfare-formula.md)

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Section II.C, Proposition 1 and equation (9), p. 104, with its proof in Appendix A, pp. 119–127. **Conditional restatement:** the published proof integrates a differential identity "between the initial and new equilibrium". This page states the path of equilibria along which that integration is carried out, and the reduced forms of the source's Lemmas 1–2, explicitly as the labeled hypothesis (P); in the monopolistic case (P) includes $n \ge 3$. Deriving (D-PC) and (D-MC) from the primitives is not claimed here; the pending prerequisites are named on the [local price-index identity](local-price-index-identity.md). (Read in the published version.)
