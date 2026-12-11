# The product of the tables is a law, for every finite value type

Let $\alpha$ be a
finite type, empty or not, and let $b$ be a Bayesian network with values in $\alpha$ on the
nodes $0, \dots, n - 1$, with table $p_k(\cdot \mid x_{\mathrm{pa}(k)})$ at node $k$. Then

$$\sum_{x \in \alpha^n} \prod_{k < n} p_k(x_k \mid x_{\mathrm{pa}(k)}) = 1.$$

For nonempty $\alpha$ the product is the joint law `BayesNet.joint` (`BayesNet.joint_eq_prod`)
and this is `BayesNet.sum_joint`; for empty $\alpha$ the network has zero nodes and the sum has a
single term, the empty product $1$.
