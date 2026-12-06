# Identifiable contrasts vanish on the design's null space

For a finite real design `X`,
a contrast `c` is identifiable from the mean voxel signal if and only if it vanishes on every
null direction of `X`: its value is constant on all coefficient vectors giving the same
prediction. No full column rank is required.

In event-related fMRI, the intended application, with a specified causal, linear time-invariant
response `h`, condition columns are predicted measurement responses
`X i j = ∑ k, h (t i - e j k)`. The complete design includes nuisance columns and an intercept
when appropriate. In the model `y = X *ᵥ β + ε`, mean-zero error makes `X *ᵥ β` the mean signal;
it does not imply temporal independence.

Source of the setting and of the block example, not of the general criterion: C. R. Pernet,
"Misconceptions in the use of the General Linear Model applied to functional MRI", Frontiers in
Neuroscience 8 (2014), Introduction, Equations (1)–(4), and "Model parameterization, parameter
estimates, and T-values", Figure 2, https://doi.org/10.3389/fnins.2014.00001.
