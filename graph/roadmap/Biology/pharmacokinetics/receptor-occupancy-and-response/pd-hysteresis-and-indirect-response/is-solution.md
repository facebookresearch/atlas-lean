# Solutions of an indirect-response model

A function $R : \mathbb{R} \to \mathbb{R}$ is a response for model `m` driven by the concentration
profile $C$, with rates $k_{in}, k_{out}$ and drug-effect parameters
$IC_{50}, SC_{50}, \gamma, I_{\max}, S_{\max}$, when $R(0) = k_{in}/k_{out}$ (the baseline $R_0$)
and at every time $t \ge 0$ it has two-sided derivative
$\mathrm{modelRHS}(m, k_{in}, k_{out}, IC_{50}, SC_{50}, \gamma, I_{\max}, S_{\max}, C(t), R(t))$
(so at $t = 0$ it is also differentiable from the left).
