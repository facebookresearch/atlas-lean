# Identity preference optimization loss

Fix a context and a finite action set $Y$. Let $\mu$ be a behavior policy, $\pi_{\mathrm{ref}}$ a reference policy, and $\pi$ a candidate policy. Assume both $\pi_{\mathrm{ref}}$ and $\pi$ are positive on the support of $\mu$. Let $\tau>0$ and let $p^*(y\succ z)$ be the probability that $y$ is preferred to $z$. Write $p_y=\mathbb E_{z\sim\mu}[p^*(y\succ z)]$. For $y,z$ in the support of $\mu$, the policy log-ratio relative to the reference is

$$
h_\pi(y,z)=\log\frac{\pi(y)\pi_{\mathrm{ref}}(z)}{\pi(z)\pi_{\mathrm{ref}}(y)}.
$$

The **IPO root-finding loss** averages the squared discrepancy between this log-ratio and the scaled difference of mean preferences over independent draws $y,z\sim\mu$:

$$
L(\pi)=\mathbb E_{y,z\sim\mu}\!\left[\left(h_\pi(y,z)-\frac{p_y-p_z}{\tau}\right)^2\right].
$$

The **population IPO loss** uses a Bernoulli label $I(y,z)$ with conditional mean $p^*(y\succ z)$:

$$
\mathbb E\!\left[\left(h_\pi(y,z)-\frac{I(y,z)}{\tau}\right)^2\right].
$$

For a nonempty finite dataset $\mathcal D$ of preferred and dispreferred action pairs $(y_w,y_l)$ in the support of $\mu$, the **sampled IPO loss** in equation (17) of the published paper is

$$
\mathbb E_{(y_w,y_l)\sim\mathcal D}\!\left[\tau\left(h_\pi(y_w,y_l)-\frac{1}{2\tau}\right)^2\right],
$$

where the expectation is the average over the dataset. With contexts, each pair is evaluated at its recorded context.

## Depends on

- [Ψ-preference optimization](psi-preference-optimization.md)

## Proof depends on

None.

## Related results

- [The unique local and global IPO minimizer](minimizers-of-the-ipo-loss/unique-minimizer.md)
- [The population IPO loss matches the root-finding loss](population-ipo-loss-equals-root-finding-loss.md)

## Sources

- M. Gheshlaghi Azar et al., [*A General Theoretical Paradigm to Understand Learning from Human Preferences*](https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html), AISTATS 2024, PMLR 238, §2 (preference probabilities), §5.1, equations (11)–(13), and §5.2, equations (16)–(17) and Algorithm 1.
