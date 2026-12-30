# Chernoff bound for a chance-low synteny index

**Definitions.** A genome is an ordered set of genes. The $k$-neighbourhood $N_k(G,g_0)$ of gene $g_0$ in genome $G$ is the set of genes at most $k$ positions upstream or downstream of $g_0$ (excluding $g_0$). For genomes $G_1, G_2$, the **$k$-synteny index** of a common gene $g_0 \in G_1 \cap G_2$ is

$$\mathrm{SI}(g_0,G_1,G_2) = |N_k(G_1,g_0) \cap N_k(G_2,g_0)|,$$

and $\mathrm{SI} = 0$ for genes not in the core set. Genes in the symmetric difference $G_1 \triangle G_2$ are **singular**.

**Null model.** Let $|G_1| = |G_2| = n > 0$, $k > 0$, $g \in G_1 \cap G_2$, $s = |G_1 \triangle G_2|$, and $p = s / (2n)$. Genomes are circular, and $g_1, \dots, g_{2k}$ are the $2k$ genes of $N_k(G_1, g)$. Under the null hypothesis, $g$ is at its original location and no rearrangement (transfer, translocation or duplication) has moved genes around it, so its synteny index is lowered only by gene gain and loss:

$$\mathrm{SI}(g, G_1, G_2) = 2k - \big|\{i \le 2k : g_i \in G_1 \triangle G_2\}\big|,$$

and each $g_i$ is singular independently with probability $p$, so that $2k - \mathrm{SI} \sim \mathrm{Bin}(2k, p)$.

**Lemma.** Under this null model, for any $\delta_{\mathrm{SI}} \in (0,1)$,

$$\Pr\Big(\mathrm{SI} < \frac{k}{n}\big(2n - |G_1\triangle G_2|\big) - \sqrt{-k\log_e\delta_{\mathrm{SI}}}\Big) \le \delta_{\mathrm{SI}},$$

i.e. a synteny index below $2k(1-p) - \sqrt{-k\log\delta_{\mathrm{SI}}}$ arises from gene gain and loss alone with probability at most $\delta_{\mathrm{SI}}$, and the significance grows exponentially as $\mathrm{SI}$ decreases.

**Corollary (neighbourhood size).** A significant low synteny index can be certified at level $\delta_{\mathrm{SI}}$ only if

$$k \ge -\frac{\log_e \delta_{\mathrm{SI}}}{4(1-p)^2}.$$


## Sources

- G. Sevillya, O. Adato, S. Snir, "Detecting horizontal gene transfer: a probabilistic approach", BMC Genomics 21(Suppl 1) (2020) 106, Definitions and methods, Lemma 1 (Eqs (1)–(5)), Corollaries 1–2 (Eq (6)) and Observation 2, <https://doi.org/10.1186/s12864-019-6395-5>, PMCID PMC7057450.
