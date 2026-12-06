# Generalized Ramanujan–Petersson conjecture for GLₙ

The generalized Ramanujan–Petersson conjecture asserts that every local component $\pi_v$ of a unitary cuspidal automorphic representation $\pi$ of $\mathrm{GL}_n(\mathbb{A}_K)$ is tempered, so that at every unramified finite place $v$ all Satake parameters satisfy $\lvert \alpha_{v,i} \rvert = 1$.

Let $K$ be a number field and let $\pi = \bigotimes'_v \pi_v$ be a **unitary cuspidal automorphic representation** of $\mathrm{GL}_n(\mathbb{A}_K)$ ($n \ge 1$).

**Conjecture (Generalized Ramanujan–Petersson conjecture for $\mathrm{GL}_n$).** For every place $v$ of $K$ (archimedean and non-archimedean), the local component $\pi_v$ is **tempered** (equivalently, its $K_v$-finite matrix coefficients lie in $L^{2 + \varepsilon}(Z(K_v) \backslash \mathrm{GL}_n(K_v))$ for every $\varepsilon > 0$). In particular:

1. At every finite place $v$ where $\pi_v$ is unramified with Satake parameter $A_{\pi_v} = \mathrm{diag}(\alpha_{v,1}, \dots, \alpha_{v,n})$ in $\mathrm{GL}_n(\mathbb{C})$,

    $$\lvert \alpha_{v,i} \rvert = 1 \qquad \text{for all } 1 \le i \le n.$$

2. For a classical holomorphic Hecke cusp newform $f \in S_k(\Gamma_0(N), \chi)$ of even weight $k$, this predicts $\lvert a_p \rvert \le 2 p^{(k-1)/2}$ for every prime $p \nmid N$.

Scope and warning for general reductive groups: the naive statement that every cuspidal automorphic representation is locally tempered is **false** for general reductive groups $G \ne \mathrm{GL}_n$ (Howe–Piatetski-Shapiro constructed non-tempered cuspidal representations of $\mathrm{Sp}_4$, accounted for by non-generic Arthur parameters). For $\mathrm{GL}_n$ every cuspidal representation is generic, and the conjecture is proved in full over global function fields (Drinfeld for $n = 2$, L. Lafforgue for all $n \ge 1$) and for regular algebraic conjugate self-dual cuspidal representations of $\mathrm{GL}_n$ over CM fields (Caraiani, Shin, Clozel). Over number fields, unconditional bounds for general $\pi$ follow from Jacquet–Shalika ($\lvert \alpha_{v,i} \rvert < q_v^{1/2}$), Luo–Rudnick–Sarnak ($q_v^{1/2 - 1/(n^2 + 1)}$), and Kim–Sarnak ($q_v^{7/64}$ for $n = 2$ over $\mathbb{Q}$, extended to all number fields by Blomer–Brumley).

## Expansion

The following are stated in Deligne (1974), Deligne–Serre (1974) and Lafforgue (2002) but are not settled by a source checked at review, so they are kept out of the statement: the same conjecture over global function fields, where it is a theorem; and the bound of item 2 for every weight $k \ge 1$, proved by Deligne for $k \ge 2$ and by Deligne–Serre for $k = 1$.

Break into: (1) local temperedness characterization for unramified representations of $\mathrm{GL}_n(K_v)$ ($\lvert \alpha_{v,i} \rvert = 1$) and archimedean places (Langlands parameters with bounded image); (2) equivalence with Deligne's bound $\lvert a_p \rvert \le 2 p^{(k-1)/2}$ for holomorphic cusp forms via adelization; (3) reduction of the conjecture for $\mathrm{GL}_n$ to Langlands functoriality of all symmetric powers $\mathrm{Sym}^m$ (Langlands 1970); and (4) distinction from general reductive groups via Arthur parameters and the Howe–Piatetski-Shapiro counterexample on $\mathrm{Sp}_4$.

## Depends on

- [Jacquet–Shalika bounds on Satake parameters](../automorphic-representations-of-gl-n/jacquet-shalika-bounds.md), for the unconditional Jacquet–Shalika bound $\lvert \alpha_{v,i} \rvert < q_v^{1/2}$
- [Tempered and unitary representations of GLₙ](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/tempered-and-unitary-representations-of-gl-n.md), for the classification of tempered representations of $\mathrm{GL}_n$
- [Satake pairs with a given local exponent](../../../NumberTheory/modular-forms-q-series/modular-forms/ramanujan-petersson-conjecture/is-satake-pair.md), for the classical Satake-pair formulation of the Ramanujan–Petersson bound

## Proof depends on

- [Tempered and unitary representations of GLₙ](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/tempered-and-unitary-representations-of-gl-n.md), for characterizing temperedness of unramified local components via $\lvert \alpha_{v,i} \rvert = 1$
- [Jacquet–Shalika bounds on Satake parameters](../automorphic-representations-of-gl-n/jacquet-shalika-bounds.md), for the baseline analytic bound on Satake parameters

## Sources

- I. Satake, "Spherical functions and Ramanujan conjecture", in *Algebraic Groups and Discontinuous Subgroups*, Proc. Sympos. Pure Math. 9, AMS, 1966, pp. 258–264 ([AMS](https://www.ams.org/books/pspum/009/)).
- P. Deligne, "La conjecture de Weil. I", Publ. Math. IHÉS 43 (1974), 273–307, §8 ([Numdam](https://www.numdam.org/item/PMIHES_1974__43__273_0/)).
- P. Deligne and J.-P. Serre, "Formes modulaires de poids 1", Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530 ([Numdam](https://www.numdam.org/item/ASENS_1974_4_7_4_507_0/)).
- R. Howe and I. I. Piatetski-Shapiro, "A counterexample to the 'generalized Ramanujan conjecture' for (quasi-) split groups", Proc. Sympos. Pure Math. 33, Part 1, AMS, 1979, pp. 315–322 ([AMS](https://www.ams.org/books/pspum/033.1/)).
- L. Lafforgue, "Chtoucas de Drinfeld et correspondance de Langlands", Invent. Math. 147 (2002), 1–241 ([DOI](https://doi.org/10.1007/s002220100174)).
- S. W. Shin, "Galois representations arising from some compact Shimura varieties", Ann. of Math. (2) 173 (2011), 1645–1741 ([DOI](https://doi.org/10.4007/annals.2011.173.3.9)); A. Caraiani, "Local-global compatibility and the action of monodromy on nearby cycles", Duke Math. J. 161 (2012), 2311–2413 ([DOI](https://doi.org/10.1215/00127094-1723706)).
- V. Blomer and F. Brumley, "On the Ramanujan conjecture over number fields", Ann. of Math. (2) 174 (2011), 581–605 ([DOI](https://doi.org/10.4007/annals.2011.174.1.18)).
- P. Sarnak, "Notes on the generalized Ramanujan conjectures", Clay Math. Proc. 4, AMS, 2005, pp. 659–685 ([Clay](https://www.claymath.org/publications/harmonic-analysis-the-trace-formula-and-shimura-varieties/)).
