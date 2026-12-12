# Wavelet Moran theorem and synchrony explained by drivers

At a fixed timescale, the synchrony of a response is the synchrony of the best-fitting driver model times the squared coherence of that model with the response, plus the synchrony of any further influences and a residual-noise term. The page states this as an exact relation for finite wavelet arrays, together with the decomposition of the model's synchrony into the synchrony of each driver and interaction terms between the drivers.

**Notation.** A *wavelet array* $u$ is a family of complex numbers $u_n(t)$ at locations $n = 1, \dots, N$ and times $t = 1, \dots, T$, the wavelet transform at one fixed timescale.

- The [wavelet mean field](mean-field.md) is $r_u(t) = \frac1N \sum_n u_n(t)$ and the [synchrony](synchrony.md) of $u$ is $\{|r_u|\}_t = \frac1T \sum_t |r_u(t)|^2$.
- The [time cross moment](time-cross.md) of $u, v : \{1, \dots, T\} \to \mathbb{C}$ is $\langle u, v\rangle = \frac1T \sum_t u(t)\overline{v(t)}$.
- The [power](power.md) of $u$ is $\mathrm{pow}(u) = \frac1N \sum_n \frac1T \sum_t |u_n(t)|^2$; normalized transforms have power one.
- The [spatial coherence](spatial-coherence.md) of $u$ and $v$ is $\Pi(u, v) = \dfrac{\frac1N \sum_n \langle u_n, v_n\rangle}{\sqrt{\mathrm{pow}(u)\,\mathrm{pow}(v)}}$, and $0$ when either power is $0$.
- For driver arrays $w^{(1)}, \dots, w^{(K)}$, complex coefficients $\beta_1, \dots, \beta_K$ and a real $c$, the [driver model](driver-model.md) is $h_n(t) = c \sum_k \beta_k w^{(k)}_n(t)$.
- For a response $x$ and a model $h$, the [attributable synchrony](attributable-synchrony.md) is $A = \{|r_h|\}_t\,|\Pi(x, h)|^2$, and the [explained fraction](explained-fraction.md) is $A / \{|r_x|\}_t$, taken to be $0$ when $\{|r_x|\}_t = 0$.
- The [interaction](interaction.md) of drivers $k$ and $l$ is $I_{kl} = \frac1T \sum_t \mathrm{Re}\big(\beta_k \overline{\beta_l}\, r_{w^{(k)}}(t)\,\overline{r_{w^{(l)}}(t)}\big)$, defined for all ordered pairs.

**Setting.** Let $N, T, K \ge 1$, let $x$ be the response array and $w^{(1)}, \dots, w^{(K)}$ the driver arrays, let $\beta_k \in \mathbb{C}$ and $c > 0$, and let $h$ be the driver model. Assume:

1. $\mathrm{pow}(x) = 1$, $\mathrm{pow}(w^{(k)}) = 1$ for every $k$, and $\mathrm{pow}(h) = 1$;
2. (*fit*) for every $\gamma \in \mathbb{C}^K$ and $d > 0$ for which the driver model $d\sum_k \gamma_k w^{(k)}$ has power one, its squared spatial coherence $|\Pi(x, \cdot)|^2$ with the response is at most that of $h$; that is, the coefficients maximize the squared spatial coherence;
3. $x_n(t) = a\, h_n(t) + e_n(t) + \nu_n(t)$ for some $a \in \mathbb{C}$ and arrays $e$ (additional influences) and $\nu$ (noise);
4. $\langle h_n, e_m\rangle = 0$, $\langle h_n, \nu_m\rangle = 0$ and $\langle e_n, \nu_m\rangle = 0$ for all locations $n, m$, and $\langle \nu_n, \nu_m\rangle = 0$ for $n \ne m$.

Independence is represented here by the vanishing of these time cross moments; they are stronger sample conditions than probabilistic independence.

**Theorem.** In this setting, writing $\Pi = \Pi(x, h)$ and $A = \{|r_h|\}_t |\Pi|^2$:

1. Each $\beta_k = |\beta_k|\, e^{i \arg \beta_k}$, with modulus (effect strength) $|\beta_k|$ and argument (phase lag) $\arg\beta_k$.
2. $\Pi = a$, and $0 \le |\Pi| \le 1$.
3. $\{|r_x|\}_t = A + \{|r_e|\}_t + \mathrm{pow}(\nu)/N$, and $0 \le \mathrm{pow}(\nu)/N \le 1/N$.
4. If $e = 0$ then $\big|\{|r_x|\}_t - A\big| \le 1/N$; if moreover $\mathrm{pow}(\nu) = 0$ then $\{|r_x|\}_t = A$. If $\{|r_e|\}_t > 0$ then $A < \{|r_x|\}_t$.
5. If $\{|r_x|\}_t > 0$ the explained fraction lies in $[0, 1]$ and equals $1 - \big(\{|r_e|\}_t + \mathrm{pow}(\nu)/N\big)/\{|r_x|\}_t$; if $\{|r_x|\}_t = 0$ it is $0$.
6. The mean field of the model is $r_h(t) = c \sum_k \beta_k\, r_{w^{(k)}}(t)$, and
$$\{|r_h|\}_t = c^2\Big[\sum_k |\beta_k|^2 \{|r_{w^{(k)}}|\}_t + \sum_k \sum_{l \ne k} I_{kl}\Big].$$
7. (*Rescaling.*) For every $z \in \mathbb{C}\setminus\{0\}$, the model with coefficients $z\beta_k$ and factor $c/|z|$ has $c/|z| > 0$ and power one, equals $\frac{z}{|z|}\, h$, and has the same synchrony as $h$ and the same squared coherence with the response.
8. (*Reinforcement and cancellation.*) Let $k \ne l$ and let $q : \{1, \dots, T\} \to \mathbb{R}$ satisfy $\beta_k r_{w^{(k)}}(t) = q(t)\, \beta_l r_{w^{(l)}}(t)$ for all $t$. If $q \ge 0$ then $I_{kl} \ge 0$, and $I_{kl} > 0$ if moreover $q(t) > 0$ and $\beta_l r_{w^{(l)}}(t) \ne 0$ for some $t$. If $q \le 0$ then $I_{kl} \le 0$, and $I_{kl} < 0$ if moreover $q(t) < 0$ and $\beta_l r_{w^{(l)}}(t) \ne 0$ for some $t$.
9. (*Phase surrogates.*) Let $Q \ge 1$ and let $\phi_{jk} \in \mathbb{C}$, $j = 1, \dots, Q$, with $|\phi_{jk}| = 1$ and $\frac1Q \sum_j \phi_{jk}\overline{\phi_{jl}} = 0$ for all $k \ne l$. Then the average over $j$ of the interactions $I_{kl}$ computed with the coefficients $\phi_{jk}\beta_k$ is $0$ for every $k \ne l$, and the average over $j$ of the synchrony of the model with coefficients $\phi_{jk}\beta_k$ and the same factor $c$ equals $c^2 \sum_k |\beta_k|^2 \{|r_{w^{(k)}}|\}_t$.

## Sources

- L. W. Sheppard, E. J. Defriez, P. C. Reid and D. C. Reuman, "Synchrony is more than its top-down and climatic parts: interacting Moran effects on phytoplankton in British seas", PLoS Computational Biology 15 (2019), e1006744, Methods (Eq. 2; wavelet Moran theorem, theorem 1 of Appendix S14; synchrony attribution theorem, theorem 2 of Appendix S17) and Results (Fig. 1, Fig. 3), <https://doi.org/10.1371/journal.pcbi.1006744> (PMCID: PMC6438443). The page states the exact finite-array version, with the approximation of the source made precise by items 3 and 4; the finite specialization and the explicit bounds are derived in the Lean proof.
