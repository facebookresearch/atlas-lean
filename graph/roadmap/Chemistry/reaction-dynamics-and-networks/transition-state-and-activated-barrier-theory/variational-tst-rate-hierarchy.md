# Garrett–Truhlar Variational Transition-State Rate Hierarchy

Classical transition-state rates computed on any dividing surface bound the exact rate from above, and variational optimization over a family of surfaces gives the ordered bounds $k_{\mathrm{exact}}\le k_{\mu\mathrm{VT}}\le k_{\mathrm{CVT}}\le k_{\mathrm{GT}}(s)$ for every surface parameter $s$.

Let $H(q,p)=\sum_{i=1}^{n}p_i^2/(2m_i)+V(q)$ be a classical Hamiltonian on $\mathbb{R}^n\times\mathbb{R}^n$ with $V\in C^2$ bounded below, at temperature $T>0$ with $\beta=1/(k_BT)$. Let $R$ and $P$ be disjoint open reactant and product regions of configuration space and let $Q_R=h^{-n}\int_{R\times\mathbb{R}^n}e^{-\beta H}\,dq\,dp$ be finite and positive. Let $\sigma\in C^1(\mathbb{R}^n)$ with $\nabla\sigma\ne 0$ on $\{s_1 < \sigma < s_2\}$, and assume that for each $s\in(s_1,s_2)$ the hypersurface $S(s)=\{\sigma=s\}$ separates $R\subset\{\sigma < s\}$ from $P\subset\{\sigma>s\}$. For $E\in\mathbb{R}$ define the generalized transition-state sum of states

$$
N_{\mathrm{GT}}(E,s)=h^{1-n}\int\delta\bigl(H(q,p)-E\bigr)\,\delta\bigl(\sigma(q)-s\bigr)\,\dot\sigma\,\theta(\dot\sigma)\,dq\,dp,\qquad \dot\sigma=\sum_{i=1}^{n}\frac{p_i}{m_i}\,\partial_i\sigma(q),
$$

assumed finite and measurable in $(E,s)$, and the generalized transition-state rate

$$
k_{\mathrm{GT}}(T,s)=\frac{1}{hQ_R}\int_{\mathbb{R}}N_{\mathrm{GT}}(E,s)\,e^{-\beta E}\,dE=\frac{k_BT}{h}\,e^{-\Delta G_{\mathrm{GT}}(T,s)/(k_BT)},
$$

the last equality defining the generalized free energy of activation $\Delta G_{\mathrm{GT}}(T,s)$, assumed finite. Define the canonical variational rate $k_{\mathrm{CVT}}(T)=\inf_{s}k_{\mathrm{GT}}(T,s)$ and the microcanonical variational rate $k_{\mu\mathrm{VT}}(T)=(hQ_R)^{-1}\int N_{\mu\mathrm{VT}}(E)\,e^{-\beta E}\,dE$ with $N_{\mu\mathrm{VT}}(E)=\inf_sN_{\mathrm{GT}}(E,s)$, assumed measurable. Let $N_{\mathrm{exact}}(E)$ be $h$ times the microcanonical flux of reactive trajectories (in $R$ at all sufficiently early times and in $P$ at all sufficiently late times) with each trajectory counted once, and $k_{\mathrm{exact}}(T)=(hQ_R)^{-1}\int N_{\mathrm{exact}}(E)e^{-\beta E}\,dE$.

Theorem. For every $E$ and every $s\in(s_1,s_2)$ one has $N_{\mathrm{exact}}(E)\le N_{\mu\mathrm{VT}}(E)\le N_{\mathrm{GT}}(E,s)$, and for every $T>0$ and every $s$,

$$
k_{\mathrm{exact}}(T)\le k_{\mu\mathrm{VT}}(T)\le k_{\mathrm{CVT}}(T)\le k_{\mathrm{GT}}(T,s).
$$

Moreover $k_{\mathrm{CVT}}(T)=\frac{k_BT}{h}\exp\bigl(-\sup_s\Delta G_{\mathrm{GT}}(T,s)/(k_BT)\bigr)$, so a parameter $s^{\ast}$ attains the canonical variational rate if and only if it maximizes $\Delta G_{\mathrm{GT}}(T,\cdot)$; if such an interior maximizer exists and $\Delta G_{\mathrm{GT}}(T,\cdot)$ is differentiable there, then $\partial_s\Delta G_{\mathrm{GT}}(T,s^{\ast})=0$.

## Context

Variational transition-state theory turns the no-recrossing defect of conventional theory into an optimization principle: since every dividing surface overestimates the classical rate, the best surface is the one of minimum flux. This underlies modern computational rate theory for gas-phase and enzymatic reactions.

## Depends on

- [Eyring–Evans–Polanyi Absolute Transition-State Rate Formula](eyring-evans-polanyi-tst-rate.md)

## Proof depends on

- [Eyring–Evans–Polanyi Absolute Transition-State Rate Formula](eyring-evans-polanyi-tst-rate.md)

## Expansion

Every reactive trajectory of energy $E$ passes from $\{\sigma < s\}$ to $\{\sigma>s\}$ and so crosses $S(s)$ in the forward direction at least once; counting all forward crossings weighted by the invariant microcanonical measure gives $N_{\mathrm{GT}}(E,s)$, so $N_{\mathrm{exact}}(E)\le N_{\mathrm{GT}}(E,s)$ for each $s$ and hence $\le N_{\mu\mathrm{VT}}(E)$. Integrating against $e^{-\beta E}$ gives $k_{\mathrm{exact}}\le k_{\mu\mathrm{VT}}$, and $\int\inf_sN_{\mathrm{GT}}(E,s)e^{-\beta E}dE\le\inf_s\int N_{\mathrm{GT}}(E,s)e^{-\beta E}dE$ gives $k_{\mu\mathrm{VT}}\le k_{\mathrm{CVT}}$; the last inequality is the definition of an infimum. The free-energy statements follow because $x\mapsto e^{-x/(k_BT)}$ is strictly decreasing. Prerequisites are the microcanonical flux measure on a hypersurface inside an energy shell (coarea formula), invariance of Liouville measure, a measurable reactive-trajectory indicator with one-count-per-trajectory bookkeeping, and measurability of the pointwise infimum over a continuum of surfaces.

## Sources

- B. C. Garrett and D. G. Truhlar, Generalized transition state theory. Classical mechanical theory and applications to collinear reactions of hydrogen molecules, J. Phys. Chem. 83 (1979) 1052–1079. [doi:10.1021/j100471a031](https://doi.org/10.1021/j100471a031)
- D. G. Truhlar and B. C. Garrett, Variational transition-state theory, Acc. Chem. Res. 13 (1980) 440–448. [doi:10.1021/ar50156a002](https://doi.org/10.1021/ar50156a002)
