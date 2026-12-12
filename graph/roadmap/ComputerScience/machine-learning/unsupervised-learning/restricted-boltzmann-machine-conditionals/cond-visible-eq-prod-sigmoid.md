# The visible conditional factorizes into sigmoids

In a binary RBM, with $v \in \{0,1\}^m$
and $h \in \{0,1\}^k$, the conditional Gibbs mass of $v$ given $h$ is the product over visible
coordinates $i$ of $\sigma(\ell'_i)$ if $v_i = 1$ and $1 - \sigma(\ell'_i)$ if $v_i = 0$, where
$\ell'_i = a_i + \sum_j W_{ij} h_j$ is the logit of visible coordinate $i$ (`visibleLogit`) and
$\sigma$ is the logistic sigmoid.
