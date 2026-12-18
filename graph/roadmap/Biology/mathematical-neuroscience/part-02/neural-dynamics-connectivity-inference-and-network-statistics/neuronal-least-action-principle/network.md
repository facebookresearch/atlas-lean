# Neuronal network

A network with $n$ network neurons and $m$ input neurons consists of input
weights $W_{\mathrm{in}} \in \mathbb{R}^{n \times m}$, recurrent weights
$W_{\mathrm{net}} \in \mathbb{R}^{n \times n}$, a transfer function
$\rho : \mathbb{R} \to \mathbb{R}$, real parameters $\tau$ (time constant) and $\beta$ (nudging
strength), a set $O$ of output neurons among the network neurons, input voltages
$u_{\mathrm{in},j}(t)$ for the input neurons and target voltages $u^*_i(t)$ for the network neurons.
Network and input neurons are indexed separately.
