# Event rate functions of the immunotherapy model

The rates `β_r(n)` of the events at
rescaled abundances `n`, with `⌊a⌋₊ = max a 0`, `⌊a⌋₋ = max (-a) 0` and `a(p) = netBirth M n p`:

* `birth g p`: `(1 - μ_g) ⌊a(p)⌋₊ n_{(g,p)}`;
* `mutation g p g' p'`: `μ_g m((g, p), (g', p')) ⌊a(p)⌋₊ n_{(g,p)}`;
* `death g p`: `(d(p) + ∑_{(g̃,p̃)} c(p, p̃) n_{(g̃,p̃)} + ⌊a(p)⌋₋) n_{(g,p)}`;
* `kill z g p`: `t(z, p) n_z n_{(g,p)}`;
* `switch g p p'`: `(s^g(p, p') + ∑_w s^g_w(p, p') n_w) n_{(g,p)}`;
* `tcellBirth z`: `b(z) n_z`; `tcellDeath z`: `d(z) n_z`;
* `stimulation z g p`: `b(z, p) n_{(g,p)} n_z`; `decay w`: `d(w) n_w`.

## Sources

- Baar et al. (2016), Section 2.2, generator (2.3) (numbering of the preprint arXiv:1505.00452v3).
