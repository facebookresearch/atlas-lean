# Proximal mediation formula for a discrete mediator

Let `false` and `true` denote exposure levels 0 and 1, and let the mediator take
values in a nonempty countable space `𝒮` with measurable singletons. Under consistency,
positivity, latent exchangeability, cross-world independence, the four proxy independences,
and completeness, observed bridges `h₁(w,m,x)` and `h₀(w,x)` also solve the latent equations
with `Z` replaced by `U`. Consequently `E[Y(1,M(0))] = ∫∫ h₀(w,x) dF(w|x) dF(x)`, with
the displayed natural direct and indirect effect refinements. These substitute the identified
cross-world mean into the effect definitions; identification of the two own-world means is
separate, as noted in Section 2.1 of the source.

Mediator positivity says that, almost surely, the conditional mediator law given `(A,U,X)`
gives every mediator value positive mass. The source states the outcome assumptions for each
fixed mediator value `m`; for a discrete mediator these suffice. Joint measurability of
`(m,ω) ↦ Ypot a m ω`
for each exposure level makes the cross-world outcome compositions measurable. All other value
spaces may be non-atomic standard Borel spaces. Completeness is imposed within fixed
`(M,X)` strata in arm 1 and fixed `X` strata in arm 0, as explained in the source's supplement,
rather than pooled over strata. Measurability, square-integrability of the bridge-equation
variables, and integrability of the target means make explicit the function class and finite
expectations used in the conditional-expectation argument. No uniqueness of either bridge is
assumed.

## Sources

- O. Dukes, I. Shpitser and E. J. Tchetgen Tchetgen, "Proximal mediation analysis", Biometrika (2023), Assumptions 1–6, Theorem 1 and Equations 2–6, https://doi.org/10.1093/biomet/asad015. The preprint https://arxiv.org/abs/2109.11904 states the identification result as Theorem 2.1; its Supplementary Material, "Completeness" and "Proof of Theorem 2.1", specifies the stratum-wise interpretation.
