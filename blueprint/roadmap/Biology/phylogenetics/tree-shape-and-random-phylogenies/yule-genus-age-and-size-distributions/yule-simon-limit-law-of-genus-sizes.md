# Yule–Simon limit law of genus sizes

This page concerns Yule's 1925 model, in which genera found new genera and species multiply within each genus, both as pure-birth processes. It asks what the frequency distribution of genus sizes, that is, of numbers of species per genus, becomes as time grows large, and how heavy its tail is.

**Yule's model.** Species within a genus multiply as a pure-birth (Yule) process $(Y_t)$ with rate $s$ started from one species, and each genus independently founds new genera at rate $g$; the number of genera $(N_t)$ is a Yule process with rate $g$ started from one genus. A newly founded (daughter) genus starts with one species; the mother genus is unaffected. The process starts at time $0$ with one primordial genus, and the derived genera are the genera founded after time $0$.

**Size frequency distribution.** Let $N^*_T(k)$ be the number of derived genera with $k$ species at time $T$. The size frequency distribution at time $T$ is $f_k(T) = \mathbb E[N^*_T(k)]/\mathbb E[N_T]$, $k \ge 1$, and its limit as $T \to \infty$ is written $\mathbb P(S = k)$, where $S = Y_D$ is the number of species of a genus whose age $D$ is independent of $Y$ and follows the exponential distribution with parameter $g$. The factor $e^{-sa}(1 - e^{-sa})^{k-1}$ is $\mathbb P(Y_a = k)$, the probability that a genus of age $a$ has $k$ species. A distribution $(p_k)$ has a power-law tail of exponent $\beta$ when $p_k$ decays like $k^{-\beta}$, in the sense that $\ln p_k/\ln k \to -\beta$ as $k \to \infty$.

**Theorem.** As $T \to \infty$ the size frequency distribution is the **Yule–Simon law** $\mathbb P(S = k) = \int_0^\infty ge^{-ga}e^{-sa}(1 - e^{-sa})^{k-1}da$, with a power-law tail of exponent $1 + g/s$.

## Sources

- Amaury Lambert, "Ages, sizes and (trees within) trees of taxa and of urns, from Yule to today", *Philosophical Transactions of the Royal Society B: Biological Sciences* 380 (2025), 20230305, <https://doi.org/10.1098/rstb.2023.0305>. Preprint version: arXiv:2409.14536 (2024), Section 2 (limit frequency distribution of sizes of derived genera and the remark following it) and Section 3, 'Urn schemes with preferential attachment', <https://doi.org/10.48550/arXiv.2409.14536>.
