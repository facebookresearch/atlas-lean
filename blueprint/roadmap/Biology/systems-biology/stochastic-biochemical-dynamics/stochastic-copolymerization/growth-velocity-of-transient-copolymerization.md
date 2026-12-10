# Growth velocity of transient copolymerization

This page concerns a stochastic copolymerization process in its transient regime, where the polymer grows without bound. It answers the question of how fast the polymer length grows with time in the long run, as a function of the attachment and detachment rates.

**Setting.** A polymer is a finite word over monomer types $\mathcal M=\{M_1,\dots,M_d\}$, the empty word being the root. The **copolymerization process** is the continuous-time Markov chain $X(t)$ on the tree of words in which a monomer $M_i$ attaches to the end of the current polymer at rate $k_i^+>0$, independently of the polymer, and the last monomer detaches at rate $k_i^->0$ if it is of type $M_i$. Let $|X(t)|$ be the polymer length, and

$$\alpha=\sum_{i=1}^d\frac{k_i^+}{k_i^-}.$$

For $\alpha>1$, let $m>0$ be the unique solution of $\sum_{r=1}^d k_r^+/(m+k_r^-)=1$, and let $\bar\sigma_r=k_r^+/(m+k_r^-)$ for each $r$.

**Theorem.** If $\alpha>1$, then almost surely
$$v=\lim_{t\to\infty}\frac{|X(t)|}{t}=\sum_{r=1}^dk_r^+-\sum_{r=1}^dk_r^-\,\bar\sigma_r\in(0,\infty).$$

## Expansion

The velocity is total attachment flux minus detachment flux, the detachment rates being weighted by $\bar\sigma$; its proof goes through Green-function ratios between neighbouring words and a renewal argument along the escape branch (Propositions 5.6-5.13).

## Sources

- D. F. Anderson, J. Ma, P. Gagrani, "Mathematical analysis for a class of stochastic copolymerization processes", *Bulletin of Mathematical Biology* 88(2) (2026), 15, Theorem 5.1, <https://doi.org/10.1007/s11538-025-01585-0> (preprint arXiv:2510.05383).
