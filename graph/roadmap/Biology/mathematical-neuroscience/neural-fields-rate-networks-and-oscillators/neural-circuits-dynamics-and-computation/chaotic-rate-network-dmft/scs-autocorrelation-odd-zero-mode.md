# The derivative of the decaying autocorrelation is an odd zero mode

Let $g>1$, $\phi(x)=\tanh x$, and let $\Delta:\mathbb R\to\mathbb R$ be the stationary decaying mean-field autocovariance of the Sompolinsky–Crisanti–Sommers network in the normalization where the field is the argument of $\phi$. For each lag $\tau\in\mathbb R$, let $(X_\tau,Y_\tau)$ be the centered Gaussian pair with both variances equal to $\Delta(0)>0$ and covariance $\Delta(\tau)$, allowing the pair to be degenerate. In this normalization the autocovariance equation is $\Delta''(\tau)=\Delta(\tau)-g^2\mathbb E[\phi(X_\tau)\phi(Y_\tau)]$. Define the operator on $L^2(\mathbb R,d\tau)$ by

$$
\mathcal H=-\frac{d^2}{d\tau^2}+1-g^2\mathbb E[\phi'(X_\tau)\phi'(Y_\tau)],
$$

with domain $H^2(\mathbb R)$, consisting of square-integrable functions whose weak derivatives through order two are square-integrable. Then $\Delta'$ is a nonzero odd function in this domain, $\mathcal H\Delta'=0$, and $\Delta'(\tau)=0$ if and only if $\tau=0$.

## Depends on

- [Newtonian potential ODE and unique decaying autocorrelation of SCS DMFT](scs-autocorrelation-newton-potential-equation.md)

## Proof depends on

- [Gaussian differentiation in the off-diagonal covariance](gaussian-off-diagonal-covariance-derivative.md)

## Sources

- A. Crisanti and H. Sompolinsky, "Path integral approach to random neural networks," Physical Review E 98(6), 062120 (2018), doi:10.1103/PhysRevE.98.062120, Section III B.2, Eqs. (48)–(49); Section III B.3, discussion following Eq. (54); and Section IV C, Eqs. (90)–(91) and the ensuing zero-mode and time-decaying-solution paragraphs.
