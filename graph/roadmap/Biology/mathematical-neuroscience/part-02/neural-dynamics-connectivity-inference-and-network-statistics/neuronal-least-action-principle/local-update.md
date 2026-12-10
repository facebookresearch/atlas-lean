# Local plasticity update

For network voltages $v$ at time $t$, the matrix $\bar e\,\bar r^{\mathsf T}$ with entries
$\bar e_i\,\bar r_j$. Here $\bar e_i = v_i - (W_{\mathrm{in}}\,\rho(u_{\mathrm{in}}(t)))_i -
(W_{\mathrm{net}}\,\rho(v))_i$ is the somato-dendritic mismatch error of network neuron $i$, and
$\bar r_j$ is the presynaptic rate of input or network neuron $j$. The plasticity rule
$\dot W = \eta\,\bar e\,\bar r^{\mathsf T}$ is its multiple by the learning rate $\eta$.
