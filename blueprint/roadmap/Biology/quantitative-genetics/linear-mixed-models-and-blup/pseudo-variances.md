# Pseudo Variances

Equations (32)–(33) of Xavier, Runcie and Habier (2024), in marker-variance,
residual-variance order: with $S$ the absorption matrix of $X$,
$\hat\sigma_\beta^2 = (Z^\top S y)^\top \beta / \operatorname{tr}(Z^\top S Z)$ and
$\hat\sigma_e^2 = y^\top r/(n - 1)$, where $\beta$ and $r$ are the state's marker effects and
residual.
The source uses these pseudo-expectation estimates to approximate REML. Their statistical
interpretation requires `n > 1` and a positive marker-variance denominator.
