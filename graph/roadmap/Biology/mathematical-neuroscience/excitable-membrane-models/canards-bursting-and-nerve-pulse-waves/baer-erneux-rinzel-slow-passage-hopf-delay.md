# Baer-Erneux-Rinzel delayed loss of stability in slow passage through Hopf

When a parameter drifts slowly through a Hopf bifurcation of a planar system with a fixed equilibrium, a solution started a small fixed distance from the equilibrium stays near it well past the Hopf point and leaves only where the integral of the real part of the eigenvalue returns to zero, the entry-exit relation.

Let $\dot x = F(x, \lambda)$ on $\mathbb{R}^2$ with $F$ of class $C^2$ and $F(0, \lambda) = 0$ for $\lambda \in [\lambda_0, \lambda_1]$, so the equilibrium $x = 0$ does not move with $\lambda$; let $D_x F(0, \lambda)$ have eigenvalues $\mu(\lambda) \pm i\omega(\lambda)$ with $\omega > 0$, $\mu(\lambda_0) < 0$, $\mu(\lambda_H) = 0$ and $\mu'(\lambda_H) > 0$ for exactly one $\lambda_H \in (\lambda_0, \lambda_1)$, and let $\Phi(\lambda) = \int_{\lambda_0}^{\lambda} \mu(s)\, ds$. Assume there is $\lambda^* \in (\lambda_H, \lambda_1)$ with $\Phi(\lambda^*) = 0$, $\Phi(\lambda) < 0$ for all $\lambda \in (\lambda_0, \lambda^*)$ and $\mu(\lambda^*) > 0$, so that $\lambda^*$ is the first return root of $\Phi$ and $\Phi$ crosses zero there transversally (both hold, for instance, if $\mu < 0$ on $[\lambda_0, \lambda_H)$ and $\mu > 0$ on $(\lambda_H, \lambda_1]$ and $\Phi(\lambda_1) > 0$). Set $\lambda = \lambda_0 + \varepsilon t$ with $0 < \varepsilon \ll 1$.

**Theorem (Baer, Erneux and Rinzel, 1989).** Under the hypotheses above, there is $r_0 > 0$, depending only on $F$ and $[\lambda_0, \lambda_1]$, such that for all fixed radii $0 < r_{\mathrm{in}} \le r_0$ and $0 < r \le r_0$ and every initial point with $|x(0)| = r_{\mathrm{in}}$ the following holds: for every $\delta > 0$, $\sup\{|x(t)| : \lambda \in [\lambda_0 + \delta, \lambda^* - \delta]\} \to 0$ as $\varepsilon \to 0$, and the first parameter value $\lambda_{\mathrm{exit}}(\varepsilon) > \lambda_H$ at which $|x(t)| = r$ satisfies

$$
\lim_{\varepsilon \to 0} \lambda_{\mathrm{exit}}(\varepsilon) = \lambda^*, \qquad \int_{\lambda_0}^{\lambda^*} \mu(\lambda)\, d\lambda = 0 .
$$

Indeed, in a smooth $\lambda$-dependent eigenbasis $\log|x(t)| = \log r_{\mathrm{in}} + \Phi(\lambda)/\varepsilon + O(1)$ while $|x| \le r_0$, because the nonlinear terms are $O(|x|^2)$ and $\int |x|\, dt$ stays bounded, and, by hypothesis, $\Phi < 0$ on $(\lambda_0, \lambda^*)$ with $\Phi'(\lambda^*) = \mu(\lambda^*) > 0$. The transversality $\mu(\lambda^*) > 0$ cannot be dropped: for $\dot z = (\mu(\lambda) + i) z - |z|^2 z$ with $\mu(\lambda) = \lambda(\lambda - 1)^2$, $\lambda_0 = -1/3$, the return root is $\lambda^* = 1$ with $\mu(1) = 0$, and near it the radial velocity at small fixed radii is inward, so the exit does not occur at $\lambda^*$. The delay $\lambda^* - \lambda_H$ is of order one and depends on $\lambda_0$ (memory effect). When the equilibrium branch moves with $\lambda$, the slow drift adds an inhomogeneous term of order $\varepsilon$; then the delay persists only for analytic systems and only up to a buffer point (Neishtadt), and it is sensitive to noise. That case is not stated here. Baer, Erneux and Rinzel derive the relation asymptotically and apply it to slow current ramps in nerve membrane models.

## Depends on

None.

## Proof depends on

- [Statement of the local Hopf bifurcation theorem on ℝᴺ](../../../systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)
- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Planar linearization along the fixed equilibrium and a smooth lambda-dependent basis putting it in rotation-dilation form.
2. Estimate of log|x| along the slow ramp: contraction for lambda < lambda_H, growth afterwards, and the O(1) control of nonlinear and basis-change terms while |x| <= r_0.
3. Exit near the zero lambda^* of Phi, the memory effect, and the different behaviour (buffer point) when the equilibrium moves with lambda.

## Sources

- [S. M. Baer, T. Erneux and J. Rinzel, *The slow passage through a Hopf bifurcation: delay, memory effects, and resonance*, SIAM J. Appl. Math. 49 (1989), 55-71](https://doi.org/10.1137/0149003)
