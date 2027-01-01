# The stationary law of the neutral Wright–Fisher Q-process

Let $\nu$ be the uniform Yaglom law on $(0,1)$ of the neutral Wright–Fisher
diffusion killed at either endpoint, and put $h(x)=x(1-x)$. Let $Q_t$ be the
transition kernel of its space-time $h$-transform, the Q-process. For $t>0$
this kernel has density $f_{2,2}(x,y;t)$, and $Q_0(x,\cdot)=\delta_x$.

The stationary probability measure is the Yaglom law weighted by the first
backward eigenfunction and normalized:

$$\pi(dy)=\frac{h(y)\,\nu(dy)}{\int_0^1 h(z)\,\nu(dz)}
=6y(1-y)\,dy,\qquad 0<y<1.$$

That is, $\pi=\mathrm{Beta}(2,2)$ and, for every $t\ge 0$ and Borel set
$A\subseteq(0,1)$,

$$\int_{(0,1)} Q_t(x,A)\,\pi(dx)=\pi(A).$$

## Depends on

- [The first Dirichlet mode and the neutral Wright–Fisher transform](neutral-dirichlet-mode-and-transform.md)
- [Yaglom limit of the neutral Wright–Fisher diffusion](yaglom-limit-of-the-neutral-wright-fisher-diffusion.md)
- [Beta density as Wright's stationary density](../wright-fisher-diffusion-with-mutation/beta-pdfreal-eq-wright-density.md)

## Proof depends on

- [The uniform law is quasi-stationary for the neutral Wright–Fisher diffusion](uniform-quasi-stationary-law-of-the-neutral-wright-fisher-diffusion.md)

## Sources

- T. E. Huillet, *A branching diffusion model of selection: from the neutral Wright-Fisher case to the one including mutations*, [arXiv:1107.2504v1](https://arxiv.org/abs/1107.2504v1) (2011), §2.5, (15)–(17) and the paragraph after (17), pp. 14–15, for the product and its neutral specialization; §4.1, (21), p. 18, for the uniform Yaglom law. The arXiv listing states that the paper is to appear in International Mathematical Forum (listing read 2026-12-21).
- R. Griffiths, P. A. Jenkins and D. Spanò, *Wright-Fisher diffusion bridges*, [arXiv:1703.00208v3](https://arxiv.org/abs/1703.00208v3) (2017), §2.1, pp. 4–6, the Beta density after (2), stationarity after (4) and the case of zero mutation in the Yaglom formula; §3.2, (25), p. 17, for the transformed parameters.
