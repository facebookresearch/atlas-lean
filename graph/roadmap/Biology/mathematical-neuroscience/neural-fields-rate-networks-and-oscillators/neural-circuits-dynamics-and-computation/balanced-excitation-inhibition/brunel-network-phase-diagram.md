# Phase diagram of Brunel's sparse excitatory–inhibitory network

Linear stability analysis of the stationary state of the mean-field system of Brunel's model A, together with numerical integration and network simulations, partitions the $(g, \nu_{\mathrm{ext}}/\nu_{\mathrm{thr}})$ plane into asynchronous and synchronous, regular and irregular states.

**Statement (as the source reports it).** Consider the [mean-field system](brunel-network-mean-field-fokker-planck-system.md) of model A with $\gamma = 0.25$, $\tau = 20$ ms, $\theta = 20$ mV, $V_r = 10$ mV, $\tau_{rp} = 2$ ms, $C_E$ large and $J$ small compared with $\theta$ (the source's saddle-node computations use $C_E = 4000$ and $J = 0.2$ mV, Sec. 4.1, and it reports that the location of the Hopf curves depends only weakly on $C_E$ and $J$, Sec. 5), and its [stationary states](brunel-network-stationary-states.md), for $0 \le g \le 8$ and $0 < \nu_{\mathrm{ext}}/\nu_{\mathrm{thr}} \le 4$. (The source's figures draw the $\nu_{\mathrm{ext}}/\nu_{\mathrm{thr}}$ axis from $0$; at $\nu_{\mathrm{ext}} = 0$ the linked rescaled form does not apply, since then $H = 1$ when $\nu_0 > 0$ and $\sigma_0 = 0$ when $\nu_0 = 0$, so this node leaves that edge out.) In the [rescaled variables](brunel-network-rescaled-fokker-planck-system.md), the linearization of the system around a stationary state has solutions proportional to $e^{\lambda t}$ exactly for the roots $\lambda$ of an eigenvalue equation, and the stationary state loses stability when a root crosses into $\operatorname{Re} \lambda > 0$. For a uniform delay $D \in \{1.5, 1.8, 2, 3\}$ ms, the resulting Hopf bifurcation curves bound the regions of the plane in which the stationary (asynchronous) state is stable: region AR (regular firing, $g < 4 = 1/\gamma$) and region AI (irregular firing, $g > 4$). Beyond these curves the network is in synchronous regular (SR) states when excitation dominates and in synchronous irregular (SI) states when inhibition dominates, with a small quasi-periodic region between the SR and SI regions. The SI states are fast (global oscillation frequency close to $1/(4D)$, at large $g$ and high $\nu_{\mathrm{ext}}$) or slow (frequency in the range 20 to 60 Hz, set by the time the network needs to recover from an almost quiescent state, which depends on the membrane time constant, for $g > 4$ and $\nu_{\mathrm{ext}}$ near $\nu_{\mathrm{thr}}$); for small $D$ the two frequency ranges are separated by a large gap, and for large enough $D$ the two branches of the stability boundary merge at an intermediate external rate. When the delays are drawn independently from a broad distribution (in the source's example, uniform on $[0, 3]$ ms), the stationary state becomes stable in the whole low-$g$ region (AR) and the region of stability of the asynchronous state is greatly enlarged.

## Depends on

- [Delayed mean-field Fokker–Planck system of Brunel's sparse excitatory–inhibitory network](brunel-network-mean-field-fokker-planck-system.md)
- [Stationary states of Brunel's sparse excitatory–inhibitory network](brunel-network-stationary-states.md)
- [Rescaled form of Brunel's mean-field system around a stationary state](brunel-network-rescaled-fokker-planck-system.md)

## Proof depends on

- [Rescaled form of Brunel's mean-field system around a stationary state](brunel-network-rescaled-fokker-planck-system.md)
- [Stationary states of Brunel's sparse excitatory–inhibitory network](brunel-network-stationary-states.md)

## Expansion

The source locates the curves numerically and describes the states beyond them from numerical integration of the nonlinear system and from network simulations, so this node states what the source reports. A good expansion splits it into the following pages, each stated precisely and proved from the source's equations, and keeps the numerical findings as reported results:

1. A definition page for the linearization of the rescaled system around $(Q_0, 0)$: the first-order system for $(Q_1, n_1)$ with operator $\mathcal{L}[Q] = \frac12 Q'' + (yQ)'$, source term $n_1(t - D)\big(G Q_0' + \frac{H}{2} Q_0''\big)$ and the linearized boundary conditions, as in Brunel 2000, Appendix A.3, Eqs. (37)–(39).
2. A lemma on eigenmodes $Q_1 = e^{\lambda t} \hat Q_1(y, \lambda)$, $n_1 = e^{\lambda t}$ of that linear system: the ODE of Eq. (40), the particular solution of Eq. (42), the homogeneous solutions in terms of confluent hypergeometric functions of Eqs. (43)–(44) with the Wronskian of Eq. (45), and the integrability condition at $y \to -\infty$ (Appendix A.3). The boundary conditions printed after Eq. (40) repeat $y_\theta$ where the reset conditions at $y_r$ are meant and print $H e^{-\lambda \tau}$ where Eq. (39) gives $H e^{-\lambda D}$; an expansion should restate them from Eqs. (38)–(39).
3. A theorem that eigenmodes exist exactly for the roots of the eigenvalue equation of Eq. (46), with its form on a Hopf line $\lambda = i\omega_c$ (Eq. (47)); the large-frequency asymptotics of Eqs. (48)–(51) behind the fast branch as a separate statement (Appendix A.3).
4. The same eigenvalue theorem for independently distributed delays, where $e^{-\lambda D}$ in Eq. (46) becomes $\int P(D) e^{-\lambda D}\, dD$ (Appendix A.4, Sec. 5.2).
5. The numerical phase diagrams (Sec. 5.1, Fig. 2; Sec. 5.2, Fig. 4; frequencies in Fig. 3) and the comparison with simulations for $C_E = 1000$, $J = 0.1$ mV, $D = 1.5$ ms (Sec. 6, Fig. 7), as reported results.

## Sources

- N. Brunel, "Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons", *Journal of Computational Neuroscience* 8(3) (2000), 183–208, Sec. 5 (Secs. 5.1–5.2, Figs. 2–4), Sec. 6 (Fig. 7) and Appendix A.3–A.4, <https://doi.org/10.1023/A:1008925309027>; author's copy: <http://webhome.phy.duke.edu/~nb170/pdfs/brunel00JCNS.pdf>.
