# Langevin equations for adaptive feedback

Write $X=(a,m)$ for activity and control, $F=(F_a,F_m)$ for their [drift](feedback-drift.md) at fixed stimulus, and $\Delta_a,\Delta_m$ for the [model diffusivities](model-parameters.md). The formal equations are

$$\dot a=F_a+\eta_a,\qquad \dot m=F_m+\eta_m.$$

The noise convention is independent Gaussian white noise, written formally as $\langle\eta_i(t)\eta_j(t')\rangle=2\Delta_i\delta_{ij}\delta(t-t')$ for $i,j\in\{a,m\}$, with Kronecker and Dirac deltas respectively. The equations are interpreted in integral form, not as pointwise derivatives of Brownian paths.

On a filtered measure space $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mu)$, a state process $X$ in $\mathbb R^2$ with real drivers $B_a,B_m$ solves these equations on nonnegative time exactly when all of the following hold:

- The drivers are standard Brownian motions independent as whole processes. All three processes are adapted to the filtration.
- For each $t\ge0$, the entire paired increment process $u\mapsto(B_a(t+u)-B_a(t),B_m(t+u)-B_m(t))$, $u\ge0$, is independent of $\mathcal F_t$.
- Almost surely, for every $t\ge0$, the drift along $X$ is integrable on $[0,t]$ and each coordinate $i\in\{a,m\}$ satisfies

    $$X_i(t)-X_i(0)=\int_0^t F_i(X(u))\,du+\sqrt{2\Delta_i}\,[B_i(t)-B_i(0)].$$

## Sources

- Ganhui Lan, Pablo Sartori, Silke Neumann, Victor Sourjik and Yuhai Tu, "The energy–speed–accuracy trade-off in sensory adaptation", *Nature Physics* 8(5) (2012), 422–428, <https://doi.org/10.1038/nphys2276>. Cited from the authors' manuscript in PubMed Central (PMC3378065), whose header identifies the final edited publication: equations (1)–(6), the definitions of $\langle a \rangle$ and $\varepsilon$ and the text between them, and the Methods section "A specific case of G(s, m)".
