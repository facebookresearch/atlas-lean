# Hurwitz stability of every positive steady state

For constant doses `u, v ≥ 0` and a state
`x` with `N₁, N₂, K > 0` and `f(u, v, x) = 0` (`f = Params.field`), every complex eigenvalue of the
Jacobian `Params.jacobian u v x` has negative real part.

## Sources

- M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix, Proposition 4 and its proof (Routh–Hurwitz criterion), corrected: with the derivative entries `∂Nᵢ'/∂K = λᵢ Nᵢ / K` the constant coefficient is always positive, so no condition beyond existence is needed (a derived correction of the source's condition (7)).
