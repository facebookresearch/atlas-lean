# Event-related fMRI design and estimable contrasts

Task fMRI measures a delayed blood-oxygenation response. A condition regressor describes the predicted time course of that measurement, not a train of measured neural spikes. Two nominal conditions cannot be separated just because their design columns have different labels.

At one voxel let $y\in\mathbb R^n$ be the signal at acquisition times $t_i$. In a linear, time-invariant response model, condition $j$ with unit events at times $e_{jk}$ and a specified causal response $h$ has regressor $X_{ij}=\sum_k h(t_i-e_{jk})$. Nuisance columns, including an intercept when appropriate, are appended. The general linear model is $y=X\beta+\epsilon$, with mean-zero error, so the mean signal is $X\beta$.

**Theorem.** Let $X$ be a real $n \times p$ design matrix and $c \in \mathbb{R}^p$ a contrast. The contrast $c^{\mathsf T}\beta$ is identifiable from the mean signal, that is, $c^{\mathsf T}\beta = c^{\mathsf T}\gamma$ for all $\beta, \gamma \in \mathbb{R}^p$ with $X\beta = X\gamma$, if and only if $c^{\mathsf T}v=0$ for every $v \in \mathbb{R}^p$ with $Xv=0$. No full column rank is required, so a contrast can be identifiable even when individual coefficients are not.

## Remarks

The source's claims beyond the statement above.

- The source's block example, in other words: for a nonconstant binary $x$ and the design columns $x$, $1-x$, $1$, the kernel is spanned by $(1,1,-1)$. The difference of the two condition coefficients is identifiable, but the individual coefficients are not (section on model parameterization, Figure 2).
- Compare the [EEG or MEG lead field](eeg-meg-lead-field.md).

## Sources

- C. R. Pernet, [“Misconceptions in the use of the General Linear Model applied to functional MRI”](https://doi.org/10.3389/fnins.2014.00001), *Frontiers in Neuroscience* 8 (2014), Introduction, Eqs. (1)–(4), and “Model parameterization, parameter estimates, and T-values,” Fig. 2. It is the source of the setting and of the block example, not of the general criterion.
