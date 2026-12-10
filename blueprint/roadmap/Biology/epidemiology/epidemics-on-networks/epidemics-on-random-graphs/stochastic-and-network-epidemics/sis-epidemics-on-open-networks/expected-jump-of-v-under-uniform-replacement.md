# Expected jump of V under uniform replacement

This page concerns one replacement event in an SIS epidemic on a fixed network of $n_0$ nodes, where one uniformly chosen node gets a fresh random infection probability. It answers how the expected value of the aggregate function $V$ changes across that event.

**Setting.** Let $x(t) \in [0,1]^{n_0}$ be the vector of infection probabilities of the $n_0$ nodes, and let the aggregate (Lyapunov) function be

$$
V(x) = \frac{1}{n_0}\|x\|^2 \in [0,1],
$$

where $\|\cdot\|$ is the Euclidean norm. At a replacement at time $t$, a uniformly chosen node is assigned a fresh infection probability drawn from a continuous law $\Theta$ on $[0,1]$ with mean $m$ and variance $\sigma^2$, and all other entries of $x$ keep their values. Here $x(t^-)$ and $x(t^+)$ are the states just before and just after the replacement.

**Proposition.** At a replacement, $\mathbb{E}[V(x(t^+))] - \mathbb{E}[V(x(t^-))] = \frac{1}{n_0}\bigl(\sigma^2 + m^2 - \mathbb{E}[V(x(t^-))]\bigr)$, for any inter-event dynamics.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

Write $V^\pm = V(x(t^\pm))$ and $x^- = x(t^-)$. Conditioning on $x^-$ and on the new value $\Theta$, replacing a uniform node gives $\mathbb{E}[V^+ \mid x^-,\Theta] = V^- - V^-/n_0 + \Theta^2/n_0$. Averaging gives the identity.

## Sources

- Renato Vizuete, Paolo Frasca and Elena Panteley, "SIS Epidemics on Open Networks: A Replacement-Based Approximation", in *2024 European Control Conference (ECC)*, IEEE, 2024, 1602–1608, <https://doi.org/10.23919/ecc64448.2024.10591224>. Preprint version: arXiv:2403.16727 (2024), Proposition 2, <https://doi.org/10.48550/arXiv.2403.16727>.
