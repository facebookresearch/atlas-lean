# Weighted Sum eq

For finite $I$, real coefficients $a_i$ and observations $y_i$, $w_{ij}\ge0$ and
$\lambda\ge0$, any global minimizer $x$ of `quadraticObjective` satisfies
$\sum_i a_i x_i=\sum_i a_i y_i$. The identity needs neither positive $a_i$ nor division by
their sum: translating every $x_i$ by the same amount leaves all pair differences unchanged.
