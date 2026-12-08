# Sampling Drift

The $i$-th coordinate of the drift of the synaptic-sampling dynamics, $b(\theta_i)\,
\partial_{\theta_i} \log p(\theta) + b(\theta_i)\, \partial_{\theta_i} \log p(x \mid \theta) + T\,
b'(\theta_i)$, for a prior $p(\theta)$, a likelihood $p(x \mid \theta)$ at a fixed input $x$, a
sampling-speed function $b \colon \mathbb{R} \to \mathbb{R}$ and a temperature $T$; the last term is
the Itô correction $T\, b'(\theta_i)$ (each derivative is read as $0$ where it does not exist).
