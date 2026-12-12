# Maccheroni–Marinacci–Rustichini dynamic variational preferences

A family of conditional variational preferences is dynamically consistent exactly when its ambiguity indices satisfy a no-gain condition, and then utilities follow a recursion that charges a one-step ambiguity cost each period.

**Setting.** Let $S$ be finite with a filtration $\mathcal{G}_0\subseteq\dots\subseteq\mathcal{G}_T$, $\mathcal{G}_0$ trivial and $\mathcal{G}_T=2^{S}$. Consumption plans $h=(h_t)$ are adapted with values in a convex set $X$. For each $t$ the conditional preference is variational:

$$
V_t(h)=\min_{p\in\Delta}\Bigl\{\mathbb{E}_p\Bigl[\sum_{\tau=t}^{T}\beta^{\tau-t}u(h_\tau)\Bigm|\mathcal{G}_t\Bigr]+c_t(p)\Bigr\},
$$

where the minimization is evaluated separately on each current atom $H$ of $\mathcal{G}_t$, and $\Delta$ there denotes the priors supported on $H$. Let $u$ be unbounded affine and $\beta>0$. Use the paper's dynamic ambiguity index, with $c_t(H,p)$ the canonical grounded lower semicontinuous convex penalty for priors on $H$. Define $\gamma_t(H,p)$ as the minimum of $c_t(H,q)$ over priors $q$ on $H$ with the same probabilities as $p$ on the successor atoms of $\mathcal{G}_{t+1}$. In the no-gain identity the continuation expectation is a sum over successor atoms $G\subseteq H$ with $p(G)>0$; at such $G$, evaluate the continuation penalty at $p(\cdot\mid G)$.

**Theorem (Maccheroni, Marinacci and Rustichini 2006).** The family $(V_t)$ is dynamically consistent if and only if, for all $t<T$ and $p\in\Delta$, the no-gain condition

$$
c_t(p)=\gamma_t(p)+\beta\,\mathbb{E}_p\bigl[c_{t+1}(p)\bigm|\mathcal{G}_t\bigr]
$$

holds. In that case $V_t(h)=\min_{p\in\Delta}\{\mathbb{E}_p[u(h_t)+\beta V_{t+1}(h)\mid\mathcal{G}_t]+\gamma_t(p)\}$.

## Expansion

- Show that dynamic consistency is equivalent to the recursive form of the conditional certainty equivalents.
- Compute the variational dual of the recursion and match indices, obtaining the decomposition of $c_t$ into a one-step part and a discounted expected future part.
- Conversely verify that the no-gain condition makes the recursion hold by interchanging the minimizations.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Maccheroni, Marinacci and Rustichini (2006), Dynamic variational preferences, Journal of Economic Theory 128](https://doi.org/10.1016/j.jet.2005.12.011)
