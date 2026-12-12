# Die-out under proportionate mixing

For a recovery rate $\gamma > 0$ and positive weights
and reproduction numbers, if the net reproduction number $R_{\mathrm{net}}$ is below $1$, every
solution starting in $[0, 1]^\iota$ decays exponentially: for every group $i$ and $t \ge 0$,
$0 \le I_i(t) \le (I_i(0) + R_i \Lambda(0) / R_{\mathrm{net}})
e^{-\gamma (1 - R_{\mathrm{net}}) t}$, where $\Lambda(0) = \sum_j w_j I_j(0)$.

Source's version: Hethcote and Yorke state the convergence to $0$, with no rate, and allow each
group its own duration of infection; Cooney et al. state it for two groups. The exponential bound
is derived here.

## Sources

- H. W. Hethcote and J. A. Yorke, *Gonorrhea Transmission Dynamics and Control*, Lecture Notes in Biomathematics 56, Springer (1984), Theorem 3.4 (p. 31 of the authors' public-domain scan of the typed manuscript, the version read); for two groups, D. B. Cooney, D. H. Morris, S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, after Eq. (10).
