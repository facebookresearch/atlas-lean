# Two-layer neural networks and Barron space

Two-layer ReLU networks $f(x) = \sum_k a_k \max(\langle w_k, x \rangle, 0)$, measured by the path
norm $\sum_k \lvert a_k \rvert \lVert w_k \rVert_1$ rather than by their width, in the approach of
W. E, C. Ma and L. Wu: the Barron space is the function space naturally attached to these
networks, on which approximation and estimation errors scale like Monte Carlo rates, $m^{-1/2}$
in the width and $n^{-1/2}$ in the sample size, independently of the input dimension $d$. The
empirical Rademacher complexity of a path-norm ball is at most $2 Q \sqrt{2 \log(2d) / n}$, by
the Rademacher calculus (homogeneity, contraction and Massart's lemma), with and without a bias
term; with a bias the proof gives $\log(2(d+1))$. The direct approximation theorem, approximation
of every Barron function by width-$m$ networks with squared error $3 \lVert f \rVert_B^2 / m$ and
path norm $2 \lVert f \rVert_B$, follows by Monte Carlo sampling of the neurons; the inverse
approximation theorem, which together with it identifies the Barron space with the functions
approximable by networks of bounded path norm, and the a priori estimate of the population risk
of the path-norm regularized estimator, which combines approximation and estimation into a
width-independent $O(n^{-1/2})$ bound, complete the picture.

- [Empirical neural tangent kernel](empirical-neural-tangent-kernel/README.md)
- [Correlation of one neuron](abs-sign-corr-neuron-le.md)
- [Direct approximation theorem for the Barron space](barron-direct-approximation.md)
- [Inverse approximation theorem for the Barron space](barron-inverse-approximation.md)
- [A single neuron lies in the Barron space](barron-norm-neuron-le.md)
- [Barron norm](barron-norm.md)
- [GD on overparameterized two-layer ReLU networks reaches zero training loss (Du et al.)](gd-on-overparameterized-two-layer-relu-networks-reaches-zero.md)
- [Barron representation](is-barron-representation.md)
- [Linear functionals on the $\ell^1$ unit ball](l1-linear-values.md)
- [ReLU neurons on the $\ell^1$ unit ball](l1-neuron-values.md)
- [Bias as an extra input coordinate](path-norm-ball-bias-values-eq.md)
- [Path-norm ball with bias on a sample](path-norm-ball-bias-values.md)
- [Path-norm ball on a sample](path-norm-ball-values.md)
- [Path norm with bias](path-norm-bias.md)
- [Path norm](path-norm.md)
- [Step 3: the $\ell^1$ ball](rademacher-complexity-l1-linear-values-l.md)
- [Step 2: contraction](rademacher-complexity-l1-neuron-values-l.md)
- [Rademacher complexity of path-norm balls of two-layer ReLU networks with bias](rademacher-complexity-path-norm-ball-bia.md)
- [Rademacher complexity of path-norm balls of two-layer ReLU networks](rademacher-complexity-path-norm-ball-val.md)
- [Step 4: Massart](rademacher-complexity-signed-columns-le.md)
- [ReLU neuron](relu-neuron.md)
- [Signed coordinate functionals](signed-columns.md)
- [Step 1: homogeneity](sup-corr-path-norm-ball-values-le.md)
- [A priori estimate of the population risk for two-layer ReLU networks](two-layer-a-priori-estimate.md)
- [Two-layer ReLU network](two-layer-re-lu.md)
- [Two-layer ReLU network with bias](two-layer-re-lubias.md)
- [The unit cube](unit-cube.md)
- [VC dimension of sign-activation neural networks](vc-dimension-of-sign-activation-neural-networks.md)
