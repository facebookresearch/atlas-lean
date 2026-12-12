# Baum-Eagon inequality: the growth transform increases polynomials with nonnegative coefficients

For a homogeneous polynomial with nonnegative coefficients on a product of simplices, the growth transform strictly increases the polynomial whenever it moves the point; the Baum–Welch step is the special case for hidden Markov likelihoods.

**Theorem (Baum–Eagon inequality).** Let $P$ be a homogeneous polynomial of degree $d\ge1$ with nonnegative coefficients in variables $x=(x_{ij})$, $1\le i\le m$, $1\le j\le q_i$, and let $D=\{x:x_{ij}\ge0,\ \sum_jx_{ij}=1\ \text{for each }i\}$. For $x\in D$ with $\sum_jx_{ij}\,\partial P/\partial x_{ij}(x)>0$ for all $i$, define

$$
\mathcal T(x)_{ij}=\frac{x_{ij}\,\dfrac{\partial P}{\partial x_{ij}}(x)}{\sum_{k=1}^{q_i}x_{ik}\,\dfrac{\partial P}{\partial x_{ik}}(x)} .
$$

Then $\mathcal T(x)\in D$ and $P(\mathcal T(x))\ge P(x)$, with strict inequality whenever $\mathcal T(x)\ne x$. A fixed point of $\mathcal T$ on the boundary of $D$ need not be a maximizer, nor a constrained stationary point (for example $P(x_1,x_2)=x_1+2x_2$ at $(1,0)$). The likelihood of a hidden Markov model, as a polynomial in the initial, transition and emission probabilities, is of this form, and where all the denominators above are positive $\mathcal T$ is the Baum–Welch reestimation map; there a Baum–Welch step strictly increases the likelihood whenever it changes the parameters, refining the monotonicity already established for Baum–Welch.

## Expansion

Baum and Eagon apply the arithmetic–geometric mean inequality to the monomials of $P$ weighted by their contributions at $x$, which shows that the weighted average of $\log(\text{monomial}(\mathcal Tx)/\text{monomial}(x))$ is nonnegative and positive unless $\mathcal Tx=x$; Jensen's inequality then gives $P(\mathcal Tx)\ge P(x)$ with equality only at fixed points. A good expansion adds pages for the growth transform, the AM–GM step and the identification of the HMM likelihood polynomial with Baum–Welch.

## Depends on

- [The log-likelihood is monotone along the Baum-Welch iterates](../../probabilistic-graphical-models/baum-welch-algorithm/log-lik-iterate-em-step-monotone.md)
- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)

## Proof depends on

- [The log-likelihood is monotone along the Baum-Welch iterates](../../probabilistic-graphical-models/baum-welch-algorithm/log-lik-iterate-em-step-monotone.md)
- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)

## Sources

- L. E. Baum, J. A. Eagon, *An inequality with applications to statistical estimation for probabilistic functions of Markov processes and to a model for ecology*, Bulletin of the American Mathematical Society 73(3):360-363, 1967. Main theorem. <https://doi.org/10.1090/S0002-9904-1967-11751-8>
