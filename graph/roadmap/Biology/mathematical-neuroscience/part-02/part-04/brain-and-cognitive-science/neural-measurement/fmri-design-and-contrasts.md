# Event-related fMRI design and estimable contrasts

Task fMRI measures a delayed blood-oxygenation response. A condition regressor describes the predicted time course of that measurement, not a train of measured neural spikes. Two nominal conditions cannot be separated just because their design columns have different labels.

At one voxel let $y\in\mathbb R^n$ be the signal at acquisition times $t_i$. In a linear, time-invariant response model, condition $j$ with unit events at times $e_{jk}$ and a specified causal response $h$ has regressor $X_{ij}=\sum_k h(t_i-e_{jk})$. Append any nuisance columns, including an intercept when appropriate. The general linear model is $y=X\beta+\epsilon$, with mean-zero error. No independence of successive errors follows from this equation.

A contrast $c^{\mathsf T}\beta$ is identifiable from the mean signal precisely when $c^{\mathsf T}v=0$ for every $v$ with $Xv=0$: parameters with the same mean differ by just such a $v$. Thus a contrast can be identifiable even when individual coefficients are not.

**Example.** In a noiseless two-condition block model let $x$ be a nonconstant binary indicator and use columns $(x,1-x,1)$. Adding $(a,a,-a)$ to the coefficients changes neither condition's fitted mean. The difference between the first two coefficients is estimable; either coefficient alone is not. This block example uses the identity response, not a physiological claim about the shape of $h$.

Compare the [EEG or MEG lead field](eeg-meg-lead-field.md): there the unidentified direction changes the sources, whereas here it changes regression coefficients without changing the predicted voxel signal.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. R. Pernet, [“Misconceptions in the use of the General Linear Model applied to functional MRI”](https://doi.org/10.3389/fnins.2014.00001), *Frontiers in Neuroscience* 8 (2014), Introduction, Eqs. (1)–(4), and “Model parameterization, parameter estimates, and T-values,” Fig. 2. The example expresses the rank deficiency there as a null direction.
