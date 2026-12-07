# Joint score of negative binomial regression

For a joint parameter $(\beta, \theta)$ and an observation $(x, y)$, with $\eta = x^\top\beta$, the joint score has coefficient block $\frac{\theta(y - e^\eta)}{\theta + e^\eta}\,x$ and shape coordinate $\sum_{j<y}1/(\theta + j) + \log\theta + 1 - \log(\theta + e^\eta) - (y + \theta)/(\theta + e^\eta)$, which for $\theta > 0$ is $\partial_\theta\log\mathrm{NB}(y; \theta, e^\eta)$.
