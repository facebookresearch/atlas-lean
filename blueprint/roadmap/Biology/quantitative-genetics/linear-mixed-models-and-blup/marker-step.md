# Marker Step

Equations (34)–(35): update one marker and its contribution to the stored residual.
With $z_j$ the $j$-th column of $Z$, the effect $\beta_j$ becomes
$b = (z_j^\top r + \beta_j z_j^\top z_j)/(z_j^\top z_j + \lambda)$, the other effects and the
intercept are unchanged, and the residual $r$ becomes $r - z_j (b - \beta_j)$. These are
equations (34)–(35) of Xavier, Runcie and Habier (2024), where
$\lambda = \hat\sigma_e^2/\hat\sigma_\beta^2 > 0$; here $\lambda$ is any real number.
