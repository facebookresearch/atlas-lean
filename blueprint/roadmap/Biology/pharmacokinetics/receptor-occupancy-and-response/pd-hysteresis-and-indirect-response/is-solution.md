# Is Solution

`R` is a response for model `m` driven by `C`: $R(0) = k_{in}/k_{out}$ (the baseline `R0`), and
at every $t \ge 0$ the function $R : \mathbb{R} \to \mathbb{R}$ has two-sided derivative
$\mathrm{modelRHS}(m, k_{in}, k_{out}, IC_{50}, SC_{50}, \gamma, I_{\max}, S_{\max}, C(t), R(t))$
(so at $t = 0$ it is also differentiable from the left).
