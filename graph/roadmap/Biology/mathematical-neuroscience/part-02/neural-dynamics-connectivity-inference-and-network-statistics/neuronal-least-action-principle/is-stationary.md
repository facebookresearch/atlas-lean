# Coordinatewise stationary action

A path $z : \mathbb{R} \to \mathbb{R}^n$ is stationary if,
for all real $a < b$, every network neuron $i$ and every infinitely differentiable $h$ of compact
support whose closed support lies in $(a, b)$, the function
$\varepsilon \mapsto \int_{(a,b)} L\big(t, z^\varepsilon(t) - \tau\,\dot z^\varepsilon(t)\big)\,dt$
has derivative $0$ at $\varepsilon = 0$ (the derivative exists). Here $z^\varepsilon$ is $z$ with
its $i$-th coordinate replaced by $z_i + \varepsilon h$, and
$L(t, v) = \tfrac12 \sum_k \big(v_k - (W_{\mathrm{in}}\,\rho(u_{\mathrm{in}}(t)))_k - (W_{\mathrm{net}}\,\rho(v))_k\big)^2 + \tfrac{\beta}{2} \sum_{o \in O} (u^*_o(t) - v_o)^2$,
with $\rho$ applied componentwise. By convention, a derivative that does not exist is $0$, and so is
the integral of a function that is not integrable.
