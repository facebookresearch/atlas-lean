# Age-structured self-organized hydrodynamics of reversing myxobacteria

**Setting.** Myxobacteria glide in the plane at constant speed $v_0$, align *nematically* with neighbours, and reverse direction at a rate that depends on the density of oppositely moving cells (contact C-signalling), except during a refractory period of fixed length $T$ after each reversal. In the individual-based model each cell carries a position, an orientation $\Theta$ subject to nematic alignment of frequency $\nu$ and angular noise of strength $D$, and an age $s$ (time since the last reversal, measured in units of $T$). Let $d$ be the noise-to-alignment ratio and

$$M_{\bar\theta}(\theta)=\frac1{Z_d}\exp\Big(-\frac1{d\,|\cos(\theta-\bar\theta)|}\Big),\qquad \langle\phi\rangle_M=\frac{\int_0^{\pi/2}\phi(\theta)e^{-1/(d\cos\theta)}\,d\theta}{\int_0^{\pi/2}e^{-1/(d\cos\theta)}\,d\theta},$$

the generalized von Mises distribution, where $Z_d=\int_{\cos\theta>0}\exp\big(-\frac1{d\cos\theta}\big)\,d\theta$. The reversal rate $\Lambda(\sigma,s)$ vanishes for $s\in[0,1]$ (refractory period) and depends on the opposing density $\sigma$ for $s>1$.

**Equilibria.** The nematic alignment operator has the equilibria $\bar f(\theta)=\rho_+M_{\bar\theta}(\theta)$ for $\cos(\theta-\bar\theta)\gt 0$ and $\rho_-M_{\bar\theta}(\theta)$ for $\cos(\theta-\bar\theta)\lt 0$: two counter-moving populations of densities $\rho_\pm(s)$ along a common axis $\bar\theta$ (defined modulo $\pi$). Given an angle of lines $\bar\theta$, a *generalized collision invariant* (GCI) associated with $\bar\theta$ is a function $\Psi_{\bar\theta}(\theta,s)$ on $[-\pi,\pi)\times[0,\infty)$ such that $\iint Q_{{\rm al},\bar\theta}(f)\,\Psi_{\bar\theta}(\theta,s)\,d\theta\,ds=0$ for all $f$ with $\bar\theta_f=\bar\theta$, where $Q_{{\rm al},\bar\theta}$ is the operator $Q_{\rm al}$ below with $\bar\theta_f$ replaced by $\bar\theta$. By the source's Lemma 2.2, the space of GCIs associated with $\bar\theta$ is spanned by $\psi^\pm_{\bar\theta}(\theta,s)=H\big(\pm\cos(\theta-\bar\theta)\big)\psi_0(s)$, with $H$ the Heaviside function and $\psi_0$ an arbitrary function of $s$, and by $g_{\bar\theta}(\theta,s)=g(\theta-\bar\theta)$, where $g$ is a function of $\theta\in[-\pi,\pi)$ alone with $g(-\theta)=-g(\theta)$ and $g(\pi-\theta)=-g(\theta)$. This $g$ enters the coefficients $d_2$ and $\mu$ below.

**Theorem (formal hydrodynamic limit).** In the hydrodynamic scaling of the kinetic equation (the source's (2.9)–(2.10)), with local interactions, the rescaled distribution $f^\varepsilon(x,\theta,s,t)$ solves

$$\varepsilon\Big(\partial_tf^\varepsilon+\nabla_x\cdot\big(v(\theta)f^\varepsilon\big)+\frac1T\partial_sf^\varepsilon\Big)=Q_{\rm al}(f^\varepsilon)+\varepsilon\,Q_{\rm rev}(f^\varepsilon),\qquad Q_{\rm al}(f)=\partial_\theta\Big(\operatorname{Sign}\big(\cos(\theta-\bar\theta_f)\big)\sin(\theta-\bar\theta_f)f+d\cos^2(\theta-\bar\theta_f)\,\partial_\theta f\Big),$$

where $\bar\theta_f$ is the local nematic mean direction of $f$, $\sigma_f^\pm$ the local masses of the two half-circles, $Q_{\rm rev}(f)=-\big(\Lambda(\sigma_f^-,s)\chi_{\{\cos(\theta-\bar\theta_f)>0\}}+\Lambda(\sigma_f^+,s)\chi_{\{\cos(\theta-\bar\theta_f)<0\}}\big)f$, and the age-zero boundary condition is

$$f(x,\theta,0,t)=T\int_0^\infty\Big(\Lambda(\sigma_f^-,s')\chi_{\{\cos(\theta-\bar\theta_f)<0\}}+\Lambda(\sigma_f^+,s')\chi_{\{\cos(\theta-\bar\theta_f)>0\}}\Big)f(x,\theta+\pi,s',t)\,ds'.$$

As $\varepsilon\to0$ (formally) $f^\varepsilon$ converges to $\bar f_{\rho_+,\rho_-,\bar\theta}$, where $\rho_\pm(x,s,t)\ge0$ and $\bar\theta(x,t)$ solve, written back in physical units,

$$\partial_t\rho_+ + d_1v_0\nabla_x\cdot(\rho_+v(\bar\theta))+\frac1T\partial_s\rho_+=-\Lambda(\sigma_-,s)\rho_+,$$

$$\partial_t\rho_- - d_1v_0\nabla_x\cdot(\rho_-v(\bar\theta))+\frac1T\partial_s\rho_-=-\Lambda(\sigma_+,s)\rho_-,$$

$$(\sigma_++\sigma_-)\partial_t\bar\theta+d_2v_0(\sigma_+-\sigma_-)(v(\bar\theta)\cdot\nabla_x)\bar\theta+\mu v_0\,v(\bar\theta)^\perp\cdot\nabla_x(\sigma_+-\sigma_-)=0,$$

with $v(\bar\theta)=(\cos\bar\theta,\sin\bar\theta)$, total group masses $\sigma_\pm=\int_0^\infty\rho_\pm\,ds$, renewal boundary conditions at age zero

$$\rho_+(x,0,t)=T\int_0^\infty\Lambda(\sigma_+,s)\rho_-\,ds,\qquad \rho_-(x,0,t)=T\int_0^\infty\Lambda(\sigma_-,s)\rho_+\,ds,$$

and coefficients

$$d_1=\langle\cos\rangle_M,\qquad d_2=\frac{\langle g\sin/\cos\rangle_M}{\langle g\sin/\cos^2\rangle_M},\qquad \mu=d\,\frac{\langle g\sin\rangle_M}{\langle g\sin/\cos^2\rangle_M}.$$

## Remarks

**The source's version.** By Lemma 2.2, for a given line angle $\bar{\theta}$, the GCIs of $Q_{\text{al}}$ that correspond to $\bar{\theta}$ form the linear span of $\psi_{\bar{\theta}}^{\pm}(\theta, s) := H(\pm \cos(\theta - \bar{\theta}))\psi_0(s)$ and $g_{\bar{\theta}}(\theta, s) := g(\theta - \bar{\theta})$, $H$ being the Heaviside step function,

$$g(\theta) = - \int_{0}^{\theta} \frac{\int_{\beta}^{\pi/2} \sin 2\alpha \exp\left(-\frac{1}{d \cos \alpha}\right) d\alpha}{\cos^2 \beta \exp\left(\frac{1}{d \cos \beta}\right)} d\beta \quad \text{for } \theta \in [0, \pi/2]$$

and $g$ being continued to $[-\pi, \pi)$ through $g(-\theta) = -g(\theta)$ and $g(\pi - \theta) = -g(\theta)$, while $\psi_0(s)$ may be any function of $s$ (upright H and d set italic) (Section 2.2.1, Lemma 2.2). The source prints $\exp(\frac{1}{d\cos\beta})$ in the denominator; the authors' companion paper (*DCDS-B* 22 (2017), Lemma 3.12; (3.35) in arXiv:1509.03124v1) prints $\exp(-\frac{\kappa}{\cos\beta})$.

Of the refractory period, the source's abstract says that its analysis shows the refractory period to be unnecessary for waves to form but essential for them to synchronize, which points to different mechanisms at the molecular level.

## Sources

- Pierre Degond, Angelika Manhart, Hui Yu, "An age-structured continuum model for myxobacteria", *Mathematical Models and Methods in Applied Sciences* 28(9) (2018), 1737–1770, <https://doi.org/10.1142/S0218202518400043>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1702.06939v2.
- Pierre Degond, Angelika Manhart, Hui Yu, "An age-structured continuum model for myxobacteria", arXiv:1702.06939v2 (2017), abstract, individual-based model (assumptions M1–M4), (2.9)–(2.10), Lemmas 2.1–2.2 (Section 2.2.1), Proposition 2.3 and the macroscopic continuous-age model in physical units ((2.17)–(2.18)), <https://doi.org/10.48550/arXiv.1702.06939>.
- Pierre Degond, Angelika Manhart, Hui Yu, "A continuum model for nematic alignment of self-propelled particles", *Discrete and Continuous Dynamical Systems – B* 22(4) (2017), 1295–1327, <https://doi.org/10.3934/dcdsb.2017063>, Lemma 3.12, (3.35), read in arXiv:1509.03124v1.
