# Fitting Rules

Supplied simulation-fitting procedures. `betaFit data` is the pair of Beta shape parameters
fitted to the sample `data`; `kernelFit data y` is the kernel fitted at the training point $y$,
nonnegative, integrable on $(0, 1)$ and of total mass $1$ there. These rules do not prescribe a
Beta estimator, kernel family, or bandwidth-selection rule.
