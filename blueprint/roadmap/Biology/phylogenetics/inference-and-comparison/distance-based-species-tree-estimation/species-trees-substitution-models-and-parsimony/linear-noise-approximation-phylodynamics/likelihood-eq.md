# SIR structured-coalescent likelihood for serial samples

**SIR structured-coalescent likelihood for serial samples** (Tang, Dudas, Bedford and
Minin, Section 2.1). Condition on an SIR trajectory in a closed population of known size
`N`, with infection rate `β(t) S I` and removal rate `γ(t) I`. In the structured-coalescent
approximation a pair merges at twice the infection intensity divided by `I²`; conditional
survival satisfies `IsPureDeathSurvival`. Thus the total rate is
`choose(l(t), 2) * 2 β(t) S(t) / I(t)`, and the event-time density is proportional to the
product of these rates at `c (k-1)` times the exponentials of the negative integrated hazards
on the sampling subintervals, for `k = 2, ..., n` and `c n = s m`.

The parameter `p` indexes any family of trajectories and parameters with the same observed
genealogy. `hDensity` specifies the generic event/survival factorization, with a positive
omitted factor independent of `p`. It does not assume the exponential integral formula.
`hGrid` supplies one finite time grid for `S`, `I`, `β` and `γ`. Each sampling-subinterval
integral is a finite sum of constant rates times overlap lengths on the common refinement.
Positive `I` prevents totalized division from changing the probabilistic interpretation;
nonnegative rates and the integrated survival equation make the conditional pure-death model
explicit.

The source's `S(t) ≈ N` reduction is stated by freezing the susceptible-count argument at
`N` and the infection parameter at a positive constant `b`: this surrogate has exactly
Kingman's rate `choose(l(t), 2) / Ne(t)`, with positive `Ne(t) = I(t) / (2 b N)`.
The frozen surrogate is evaluated independently of `hClosed`; a closed SIR trajectory with
positive `I` cannot itself have `S = N`. No quantitative approximation error is asserted.

## Sources

- M. Tang, G. Dudas, T. Bedford and V. N. Minin, "Fitting stochastic epidemic models to gene genealogies using linear noise approximation", arXiv:1902.08877 (2019), Section 2.1, https://doi.org/10.48550/arXiv.1902.08877; published in The Annals of Applied Statistics 17 (2023), 1–22, https://doi.org/10.1214/21-aoas1583.
