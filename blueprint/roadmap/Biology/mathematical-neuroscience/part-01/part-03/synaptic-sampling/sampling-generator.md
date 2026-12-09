# Sampling Generator

The generator $\mathcal{L} f(\theta) = \sum_{i=1}^{M} \big( A_i(\theta)\, \partial_{\theta_i}
f(\theta) + T\, b(\theta_i)\, \partial_{\theta_i}^2 f(\theta) \big)$ of the Itô SDE
$d\theta_i = A_i(\theta)\, dt + \sqrt{2 T b(\theta_i)}\, dW_i$ ($i = 1, \dots, M$, independent
Brownian motions $W_i$), where $A_i$ is the sampling drift: its diagonal covariance is
$2 T b(\theta_i)$, so the second-derivative coefficient is $T b(\theta_i)$ (each derivative is read
as $0$ where it does not exist).
