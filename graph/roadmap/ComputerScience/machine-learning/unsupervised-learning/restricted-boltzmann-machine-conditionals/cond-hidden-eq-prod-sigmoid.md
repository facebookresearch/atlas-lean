# The hidden conditional factorizes into sigmoids

In a binary RBM, with $v \in \{0,1\}^m$ and
$h \in \{0,1\}^k$, the conditional Gibbs mass of $h$ given $v$ is the product over hidden
coordinates $j$ of $\sigma(\ell_j)$ if $h_j = 1$ and $1 - \sigma(\ell_j)$ if $h_j = 0$, where
$\ell_j = b_j + \sum_i v_i W_{ij}$ is the logit of hidden coordinate $j$ (`hiddenLogit`) and
$\sigma$ is the logistic sigmoid.
