# Finite-time blow-up for average-excitatory NNLIF networks

For reset `V_R < V_F`, positive
connectivity `b` and a positive diffusion lower bound `a_m > 0`, assume `h(v,n) + v ≥ b n` for
`v ≤ V_F`, `n ≥ 0`, and `a(n) ≥ a_m` for `n ≥ 0`. If `μ > max (V_F / a_m) (1 / b)` and the initial
probability density has exponential moment at least `(exp (μ V_F) - exp (μ V_R)) / (b μ)`, there is
no global-in-time weak solution. This explicit, non-strict concentration threshold is the one in the
source's proof. Nonnegativity, integrability and unit mass of the initial datum are the model's
standing assumptions. The weak formulation uses smooth tests with bounded values and time
derivatives, as well as the source's voltage-derivative bounds; this convention ensures finite time
and endpoint pairings without imposing extra tail moments and retains the exponential multiplier.
The weak solutions considered carry finite weak pairings for general coefficients.

## Sources

- M. J. Cáceres, J. A. Carrillo and B. Perthame, "Analysis of Nonlinear Noisy Integrate&Fire Neuron Models: blow-up and steady states", Journal of Mathematical Neuroscience 1 (2011), 7, Definition 2.1 and Theorem 2.2, https://doi.org/10.1186/2190-8567-1-7; preprint arXiv:1010.4683, https://doi.org/10.48550/arXiv.1010.4683.
