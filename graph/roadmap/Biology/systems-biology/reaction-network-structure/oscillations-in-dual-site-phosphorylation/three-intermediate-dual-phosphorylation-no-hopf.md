# Three-intermediate dual phosphorylation: no Hopf

This page concerns the ordered, distributive dual-site phosphorylation network when exactly three of its four enzyme–substrate intermediates are kept. It asks whether these reduced networks, and their versions with irreversible steps, can undergo a Hopf bifurcation, which is the usual route to oscillations.

**Setting.** In the full distributive and sequential dual-site phosphorylation network, a kinase $K$ phosphorylates $S_0\to S_1\to S_2$ and a phosphatase $F$ dephosphorylates $S_2\to S_1\to S_0$. Here $S_0,S_1,S_2$ are the substrate phosphorylated at no site, at the first site and at both sites. Each step proceeds through an enzyme–substrate intermediate ($KS_0, KS_1, FS_2, FS_1$) via a motif $E+S\rightleftharpoons ES\to E+S'$, where $E$ is the enzyme, $S$ the substrate form it acts on, $ES$ the intermediate and $S'$ the resulting substrate form. Removing some intermediates gives mixed mechanisms in which a step occurs directly ($E+S\to E+S'$). Up to the symmetry exchanging kinase and phosphatase, the networks with exactly three intermediates are

$$\mathcal{G}_1:\quad S_0+K\rightleftharpoons KS_0\to S_1+K\rightleftharpoons KS_1\to S_2+K, \qquad S_2+F\rightleftharpoons FS_2\to S_1+F\to S_0+F,$$

$$\mathcal{G}_2:\quad S_0+K\rightleftharpoons KS_0\to S_1+K\rightleftharpoons KS_1\to S_2+K, \qquad S_2+F\to S_1+F\rightleftharpoons FS_1\to S_0+F,$$

with mass-action kinetics. The total amounts are the conserved totals of kinase, of phosphatase and of substrate, counting both the free forms and the forms bound in intermediates. A (simple) Hopf bifurcation occurs at a positive steady state when a single pair of complex-conjugate eigenvalues of the Jacobian matrix crosses the imaginary axis as one parameter varies.

**Theorem.** Neither $\mathcal{G}_1$ nor $\mathcal{G}_2$, nor any network obtained from them by making some or all reversible reactions irreversible, admits a Hopf bifurcation, for any choice of positive rate constants and total amounts.

## Remarks

The source's claims beyond the statement above. When phosphorylation is processive (one encounter with the kinase phosphorylates both sites) and dephosphorylation is distributive, the dual phosphorylation network admits Hopf bifurcations and periodic solutions; when two of the four intermediates are removed and all reactions are irreversible, the network admits no Hopf bifurcation (abstract; Section 1; Example 3.8).

## Sources

- E. Feliu, N. Kaihnsa, "Network reduction and absence of Hopf bifurcations in dual phosphorylation networks with three intermediates", *Studies in Applied Mathematics* 157(3) (2026), e70268, Section 1 (network (1), $\mathcal{G}_1$, $\mathcal{G}_2$), Section 2.2, Theorem 4.1, <https://doi.org/10.1111/sapm.70268> (preprint arXiv:2405.16179; locators refer to the arXiv version).
