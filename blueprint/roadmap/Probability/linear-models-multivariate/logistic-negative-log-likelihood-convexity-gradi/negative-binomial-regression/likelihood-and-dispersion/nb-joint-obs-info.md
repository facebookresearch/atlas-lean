# Joint observed information of negative binomial regression

For a shape $\theta$, design $X$, offset $o$, counts $y$ and coefficients $\beta$, the joint observed information is the sum over observations of the one-observation observed-information matrices at $\eta_i = (X\beta)_i + o_i$. For $\theta > 0$ and every direction $d$, the derivative at $t = 0$ of $t \mapsto \nabla\ell(p + td)\cdot d$ is $-d^\top Jd$ (hasDerivAt_nbJointScore_line), where $\ell$ is the joint log-likelihood, $p = (\beta, \theta)$ and $J$ is this matrix.
