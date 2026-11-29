# Well-posedness and absorbing sets of the Liley mean field EEG model

**Model.** The Liley et al. mean field model of the neocortex describes, on a periodic spatial domain $\Omega$, mean soma membrane potentials $v = (h_e, h_i)$ of excitatory and inhibitory populations, synaptic activities $i$ (four components, $ee, ei, ie, ii$) and long-range cortico-cortical pulse densities $w$:

$$\Phi\,\partial_t v + v - J_1 i + J_2 v\, i^{\mathsf T}\Psi J_4 + J_3 v\, i^{\mathsf T}\Psi J_5 = 0,$$

$$\partial_t^2 i + 2\Gamma\partial_t i + \Gamma^2 i - e\Upsilon\Gamma J_6 w - e\Upsilon\Gamma N J_7 f(v) = e\Upsilon\Gamma g,$$

$$\partial_t^2 w + 2\nu\Lambda\partial_t w - \tfrac32\nu^2\Delta w + \nu^2\Lambda^2 w - \nu^2\Lambda^2 M J_8 f(v) = 0,$$

where $f$ is the sigmoidal firing-rate function, $g$ the subcortical input, the $J_k$ are constant selection matrices, and the remaining symbols are diagonal matrices of positive biophysical constants (membrane time constants, synaptic rate constants, conduction speed $\nu$, axonal decay $\Lambda$). The first equation is an ODE with bilinear (reversal-potential) coupling, the second a damped linear oscillator, and the third a damped telegraph-type wave equation.

**Theorem.**

1. *(Weak solutions.)* For $g \in L^2(0, T; L^2)$ and initial data $v_0, i_0, i_0' \in L^2$, $w_0 \in H^1$, $w_0' \in L^2$, there is a unique $\Omega$-periodic weak solution, depending continuously on the data, so the weak solution operators form a continuous semigroup.
2. *(Strong solutions.)* If moreover $w_0 \in H^2$ and $w_0' \in H^1$, the solution is a unique strong solution with the corresponding additional regularity.
3. *(Biophysical invariance.)* Let $D_g = \{\ell \in L^2 : \ell \ge 0 \text{ a.e.}\}$, let $D_i = \{(\ell, \ell') \in L^2 \times L^2 : \ell \ge 0,\ \ell' + \Gamma\ell \ge 0 \text{ a.e.}\}$, and let $D_w^0$ be the wave region of pairs $(w_0, w_0') \in W^{1,\infty} \times L^\infty$ with $w_0' + \nu\Lambda w_0 \ge 0$ a.e. and $w_0(y) + \partial_y w_0(y)\,(y - x) \ge 0$ for a.e. $x \in \Omega$, $y \in B(x,t)$ and every $t > 0$. For $g \in L^2(0,\infty; D_g)$ and initial data $(v_0, (i_0, i_0'), (w_0, w_0'))$ in $D_{\mathrm{Bio}} = L^2 \times D_i \times D_w^0$, the solution has $w \ge 0$ and $(i, \partial_t i) \in D_i$ a.e. in $\Omega$ for all $t \ge 0$. Hence the sets $D_w$ and $D_s$ of weak and strong initial data from which $i \ge 0$ and $w \ge 0$ a.e. for all $t \ge 0$ are nonempty ($D_{\mathrm{Bio}} \subset D_w$ and $D_{\mathrm{Bio}} \cap \{w_0 \in H^2,\ w_0' \in H^1\} \subset D_s$), closed and positively invariant; they are the phase spaces of items 4 and 5. Positive invariance of $D_{\mathrm{Bio}}$ itself is not claimed, and it is not used as a phase space.
4. *(Dissipativity.)* For bounded nonnegative input, $g \in L^\infty(0,\infty;D_g)$ with $D_g$ as in item 3, the weak and strong semigroups restricted to the biophysical phase sets $D_w$ and $D_s$ of item 3 possess bounded absorbing sets in those phase sets, under explicit inequalities on the parameters that hold over the whole biophysical range.
5. *(No compact global attractor in general.)* For time-independent bounded $g$, there are parameter values for which the set of equilibria is noncompact, so the semidynamical system lacks asymptotic compactness and has no compact global attractor.

## Expansion

Galerkin approximation in Fourier modes on the periodic domain with energy estimates gives existence; the bilinear terms $v\, i^{\mathsf T}$ are controlled because $v$ obeys a pointwise linear ODE in which $i$ enters multiplicatively, giving Grönwall-type bounds. Absorbing sets come from the damping in each subsystem and the boundedness of the sigmoid $f$. Asymptotic compactness fails because the $v$-equation has no spatial smoothing: equilibria can be spatially rough, and a noncompact continuum of equilibria rules out a compact attractor. This explains why simulations of the model can show highly complex, initial-condition-dependent behaviour.

Item 3 combines Proposition 5.3 (nonnegativity of $w$ from data in the wave region), Proposition 5.6 (positive invariance of $D_i$ when $w \ge 0$ and $g \ge 0$) and Remark 5.7; the remark notes that $D_{\mathrm{Bio}}$ is not shown positively invariant, which is why the source passes to the maximal sets $D_w$, $D_s$ of (5.25), closed because the semigroups are continuous (Propositions 5.1 and 5.2) and positively invariant by definition. Notation: the source writes $\mathcal D_w$ both for the wave region in Proposition 5.3, display (5.15), and for the set of weak initial data in (5.25) (with a roman subscript); this page calls the first $D_w^0$ and keeps $D_w$, $D_s$ for the sets of (5.25). Proposition 5.3 states the wave region with $t \in (0, T]$ for a fixed horizon $T$; the condition above for every $t > 0$ is that region for every horizon, which is what Remark 5.7 uses to keep $w \ge 0$ for all time.

## Sources

- Farshad Shirani, Wassim M. Haddad and Rafael de la Llave, "On the Global Dynamics of an Electroencephalographic Mean Field Model of the Neocortex", SIAM Journal on Applied Dynamical Systems 16 (2017), 1969–2029, <https://doi.org/10.1137/16m1098577>; numbering as in arXiv:1610.03140: Theorems 4.5, 4.7, 6.2, 6.3 and 7.5, Propositions 5.1–5.6, Remark 5.7 and the definition (5.25) of the biophysical phase spaces.
