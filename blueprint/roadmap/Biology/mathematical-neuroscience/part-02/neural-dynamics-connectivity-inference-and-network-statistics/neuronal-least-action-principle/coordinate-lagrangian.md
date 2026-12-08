# Coordinate Lagrangian

For a voltage path $u : \mathbb{R} \to \mathbb{R}^n$ and a network
neuron $i$, the function $(t, y, v) \mapsto L(t, w)$. Here $w$ is $u(t)$ with its $i$-th coordinate
replaced by $y - \tau v$ (all other coordinates keep their values on the path), and $L$ is the
network Lagrangian
$L(t, w) = \tfrac12 \sum_k \big(w_k - (W_{\mathrm{in}}\,\rho(u_{\mathrm{in}}(t)))_k - (W_{\mathrm{net}}\,\rho(w))_k\big)^2 + \tfrac{\beta}{2} \sum_{o \in O} (u^*_o(t) - w_o)^2$.
