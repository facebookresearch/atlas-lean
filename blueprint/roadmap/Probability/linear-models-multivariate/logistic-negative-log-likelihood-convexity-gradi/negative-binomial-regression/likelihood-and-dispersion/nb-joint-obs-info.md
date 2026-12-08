# Joint observed information of negative binomial regression

For a shape $\theta$, design
$X$, offset $o$, counts $y$ and coefficients $\beta$, the joint observed information is the sum over
observations of the one-observation observed-information matrices (see `nbObsInfoRow`) at
$\eta_i = (X\beta)_i + o_i$. See `hasDerivAt_nbJointScore_line` (the joint observed information is
minus the Hessian).
