# The index of $\mathbb{Z} + f\mathcal{O}_K$ in $\mathcal{O}_K$

Let $K \neq \mathbb{Q}$ be a
number field of degree $n = [K : \mathbb{Q}] \geq 2$ with ring of integers $\mathcal{O}_K$
(`integralClosure ℤ K`) and let $f$ be a positive integer. Then the additive subgroup
$\mathbb{Z} + f\mathcal{O}_K$ (`NumberField.orderOfConductor`, viewed inside $\mathcal{O}_K$) has
index $f^{n-1}$ in $\mathcal{O}_K$.

K. Conrad, *The conductor ideal of an order*, Example 2.2 (p. 2): "$\mathcal{O}_K/O \cong
\bigoplus_{i=2}^n \mathbb{Z}/c\mathbb{Z} \cong (\mathbb{Z}/c\mathbb{Z})^{n-1}$" for
$O = \mathbb{Z} + c\mathcal{O}_K$. Here we prove only the index, from the tower
$f\mathcal{O}_K \subseteq O \subseteq \mathcal{O}_K$ with $[\mathcal{O}_K : f\mathcal{O}_K] = f^n$
and $[O : f\mathcal{O}_K] = f$.
