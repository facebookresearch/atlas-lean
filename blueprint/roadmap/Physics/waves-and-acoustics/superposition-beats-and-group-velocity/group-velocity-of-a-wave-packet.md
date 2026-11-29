# Group velocity of a narrow-band wave packet

For waves with dispersion relation $\omega = \omega(k)$, the group velocity at $k_0$ is $v_g = \omega'(k_0)$: the envelope of a packet built from wavenumbers within $\delta$ of $k_0$ moves approximately rigidly at $v_g$, up to an error that grows linearly in time with rate $\tfrac12\delta^2\sup|\omega''|$ relative to $\|a\|_1$, while crests move at $v_p = \omega(k_0)/k_0$.

**Definition.** Let $\omega$ be $C^2$ on an open interval containing $[k_0-\delta,k_0+\delta]$, $\delta>0$. The group velocity at $k_0$ is $v_g = \omega'(k_0)$ and, for $k_0\ne0$, the phase velocity is $v_p = \omega(k_0)/k_0$.

**Envelope property.** For $a\in L^1$ supported in $[k_0-\delta,k_0+\delta]$, the packet $u(x,t) = \int a(k)e^{i(kx-\omega(k)t)}\,dk$ satisfies

$$u(x,t) = e^{i(k_0x-\omega(k_0)t)}\left(\mathcal A(x-v_gt) + \mathcal R(x,t)\right),\qquad \mathcal A(\xi) = \int a(k)e^{i(k-k_0)\xi}dk,$$

with $|\mathcal R(x,t)|\le\tfrac12\,|t|\,\delta^2\sup|\omega''|\,\|a\|_1$.

Examples: $\omega = ck$ gives $v_g = v_p = c$; deep-water gravity waves $\omega = \sqrt{gk}$ ($k>0$) give $v_g = v_p/2$; $\omega = \sqrt{c^2k^2+\mu^2}$ ($\mu>0$) gives $v_pv_g = c^2$ and $|v_g|<c$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Factor out the carrier; the remaining phase is $(k-k_0)x - (\omega(k)-\omega(k_0))t$. Replace $\omega(k)-\omega(k_0)$ by $v_g(k-k_0)$, with error at most $\sup|\omega''|\,(k-k_0)^2/2$ by Taylor's theorem, and use $|e^{i\theta}-1|\le|\theta|$. The beat pattern of two waves is the two-component case. For the relativistic example, $v_g = c^2k/\omega$ is the particle velocity $pc^2/E$ of a de Broglie wave.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 48-4 to 48-6: [Chapter 48](https://www.feynmanlectures.caltech.edu/I_48.html).
