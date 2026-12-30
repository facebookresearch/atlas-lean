# Efficient tilting of T-cell stimulation sums

This page concerns the T-cell activation model, in which a T-cell activates when its total stimulation from an antigen-presenting cell passes a threshold. It asks whether the normalized stimulation sums of this model fit the large-deviation framework for efficient importance sampling of the activation probability.

**T-cell stimulation model.** A T-cell meets an antigen-presenting cell carrying $m$ antigens. A receptor–antigen binding with mean dwell time $\tau$ lasts an $\mathrm{Exp}(1/\tau)$ time and sends a signal only if it lasts at least one time unit, so that antigen contributes the stimulation rate

$$w(\tau) = \frac{1}{\tau}\, e^{-1/\tau},$$

which is maximal at $\tau = 1$ (optimal dwell time). Dwell times $\mathcal{T}_j$ of the different antigen types are random (for instance $\mathrm{Exp}$ with mean $\bar\tau$), and the total stimulation is $G_m = \sum_j z_j\, w(\mathcal{T}_j)$ with antigen copy numbers $z_j$ (constitutive self, variable self, and foreign antigen classes). There are $m^{(c)}$ constitutive types with weight $q z^{(c)}$, $m^{(v)}$ variable types with weight $q z^{(v)}$, and $m^{(f)} \in \{0, 1\}$ foreign types with weight $z^{(f)}$, so $m = m^{(c)} + m^{(v)} + m^{(f)}$. Here $M = m^{(c)} z^{(c)} + m^{(v)} z^{(v)}$ and $q = (M - z^{(f)})/M$ displaces self antigens so that the total number of antigens stays $M$. The T-cell activates when $G_m \ge g_{\mathrm{act}}$.

**Normalized sums.** The model is embedded in a sequence of models with $n = n^{(c)} + n^{(v)} + n^{(f)}$ antigen types of the three classes, with total stimulation $G_n$ built in the same way (with $q$ replaced by $q_n = (n^{(c)} z^{(c)} + n^{(v)} z^{(v)} - n^{(f)} z^{(f)})/(n^{(c)} z^{(c)} + n^{(v)} z^{(v)})$), and $n^{(k)}/n \to m^{(k)}/m$ for each class $k$. $P_n$ is the law of $G_n/n$, and the rare event is $A = [g_{\mathrm{act}}/m, \infty)$ with $\mathbb{E}(G_m)/m < g_{\mathrm{act}}/m < M w(1)/m$.

**Hypotheses.** These are the hypotheses of [Unique efficient tilt at a dominating point](unique-efficient-tilt-at-a-dominating-point.md), for laws $P_n$ of normalized sums $S_n/n$ with scaled cumulant generating function $\Lambda(\vartheta) = \lim_n n^{-1}\log \mathbb{E}\, e^{n\langle\vartheta, S_n/n\rangle}$ and a rare event $A$. First, the Gärtner–Ellis hypotheses hold. The limit $\Lambda$ exists in $[-\infty, \infty]$, $0$ is interior to $\mathcal{D}_\Lambda = \{\vartheta : \Lambda(\vartheta) < \infty\}$, $\Lambda$ is lower semicontinuous and differentiable on the interior of $\mathcal{D}_\Lambda$, and either $\mathcal{D}_\Lambda$ is the whole space or $|\nabla\Lambda|$ tends to infinity at its boundary. The good rate function is then $I = \Lambda^*$, $I(x) = \sup_\vartheta[\langle x, \vartheta\rangle - \Lambda(\vartheta)]$. Second, $A$ has a dominating point $a$ and $\vartheta^*$ is the unique solution of $\nabla\Lambda(\vartheta) = a$. A dominating point is a boundary point $a$ of $A$ for which this solution is unique and $A$ lies in the half-space $\{x : \langle\vartheta^*, x - a\rangle \ge 0\}$. Third, the moment condition $\limsup_n n^{-1}\log \mathbb{E}\, e^{\gamma n\langle\pm\vartheta^*, S_n/n\rangle} < \infty$ holds for some $\gamma > 1$. Fourth, $A$ is a continuity set for $I$ and for $I + \langle\vartheta^*, \cdot\rangle$, that is, each function has the same infimum over the interior and over the closure of $A$.

**Lemma.** The normalized T-cell stimulation sums (independent, non-identically distributed summands over the antigen classes) satisfy these hypotheses, for the activation event $A$ above.

## Remarks

The source's claims beyond the statement above. In the T-cell model $\vartheta^*$ solves a one-dimensional equation equating $g_{\mathrm{act}}/m$ with the class-weighted tilted means of $w(\mathcal{T})$, computed from the moment-generating function $\psi(t) = \bar\tau^{-1}\int_0^\infty \exp\big(t\, e^{-1/\tau}/\tau - \tau/\bar\tau\big)\, d\tau$ (Section 4.3, Lemma 2, Eq. (32)). With $N = 10000$ samples per threshold, importance sampling easily gets beyond $g_{\mathrm{act}} = 900$, where the activation probabilities get down to $10^{-20}$ (Section 5.1.1).

## Sources

- Florian Lipsmeier, Ellen Baake, "Rare Event Simulation for T-cell Activation", Journal of Statistical Physics 134 (2009), 537–566, <https://doi.org/10.1007/s10955-008-9672-2>. Published version of arXiv:0901.2227, cited next; locators there refer to the arXiv version.
- Florian Lipsmeier, Ellen Baake, "Rare event simulation for T-cell activation", arXiv (2009). Definitions 1–2, Lemma 2 (Section 4.3, Eq. (32)), Section 5.1.1. <https://doi.org/10.48550/arXiv.0901.2227>
