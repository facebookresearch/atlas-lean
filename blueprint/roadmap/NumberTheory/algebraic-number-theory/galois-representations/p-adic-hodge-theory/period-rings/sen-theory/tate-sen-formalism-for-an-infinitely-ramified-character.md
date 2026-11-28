# Almost étale condition and twisted invertibility in Sen's situation

Let $K$ be a $p$-adic field (a field of characteristic $0$ complete for a discrete valuation with perfect residue field of characteristic $p$), $C = C_K$ the completion of $\bar K$ with the valuation $v$ normalized by $v(p) = 1$, and $A$ the ring of integers of a finite extension of $\mathbb{Q}_p$ contained in $K$. In **Sen's situation**, $\psi \colon G_K \to A^\times$ is a continuous character satisfying:

- its image contains $\mathbb{Z}_p$ as an open subgroup; topologically $\psi(G_K) = \Gamma \times \mu$, with $\Gamma$ a finitely generated $\mathbb{Z}_p$-module of rank $1$ and $\mu$ finite of order prime to $p$;
- it is infinitely ramified, that is $\psi(I_K)$ is infinite.

Its splitting field $K_\infty$ is abelian over $K$ and is a $\mathbb{Z}_p$-extension of a finite extension of $K$. Put $H_0 = G_{K_\infty}$, $\Gamma_n = p^n\Gamma$, and $K_n = K_\infty^{\Gamma_n}$, so that $K_\infty = \bigcup_n K_n$; the cyclotomic character is one example. Then:

1. for every $c_1 > 0$ and all open subgroups $H_1 \subseteq H_2$ of $H_0$ there is $\alpha \in C^{H_1}$ with $v(\alpha) > -c_1$ and $\sum_{\tau \in H_2/H_1} \tau(\alpha) = 1$ (axiom (TS1));
2. if $K_\infty/K$ is an infinitely ramified $\mathbb{Z}_p$-extension (as after replacing $K$ by a suitable $K_n$) and $\gamma_0$ is a topological generator of $\Gamma = \operatorname{Gal}(K_\infty/K)$, then for every $\lambda \in 1 + \mathfrak{m}_K$ that is not a $p$-power root of unity the bounded $K$-linear operator $\gamma_0 - \lambda$ on $\hat K_\infty$ is bijective, with bounded inverse.

The two clauses are kept together because both are proved by the same inputs, Tate's ramification estimates for this tower; they correspond to Fontaine–Ouyang's Corollary 1.96 and Proposition 1.104 (3) for a totally ramified layer.

## Depends on

- [Tate's normalized traces](tate-normalized-traces.md), for $\hat K_\infty$ and the tower $(K_n)$

## Proof depends on

- [Tate's trace theorem for a totally ramified Z_p-extension](ramification-estimates-for-z-p-extensions/tate-s-trace-theorem-for-a-totally-ramified-z-p-extension.md), for Tate's theorem that $\operatorname{Tr}_{M_1/M_2}(\mathcal{O}_{M_1}) \supseteq \mathfrak{m}_{M_2}$ for finite extensions $M_1/M_2$ with $M_2 = L_\infty$ for a finite extension $L$ of $K$ (Brinon–Conrad, Theorem 13.1.2; Fontaine–Ouyang, Proposition 1.95, after passing to a totally ramified layer), and for the existence of elements of $\mathfrak{m}_{M_2}$ of arbitrarily small positive valuation, $M_2/L$ being infinitely ramified (clause 1)
- [Tate's normalized traces](tate-normalized-traces.md), for axiom (TS3) in Sen's situation (Brinon–Conrad, Proposition 14.1.7, from the normalized traces of Lemma 14.1.4): a $\Gamma$-stable splitting $\hat K_\infty = K \oplus X$ with $\gamma_0 - 1$ bijective on $X$ and $(\gamma_0 - 1)^{-1}$ of operator norm at most $p^{c_3}$, uniformly over the layers $K_n$ (clause 2); and a geometric series of bounded operators on the complete space $X$, applied to $\gamma_0^{p^r} - \lambda^{p^r}$ for large $r$, of which $\gamma_0 - \lambda$ is a commuting factor
- [Galois invariants of C for a p-adic field](galois-invariants-of-c-for-a-p-adic-field.md), for $C^{G_{L_\infty}} = \hat L_\infty$ (Brinon–Conrad, Proposition 2.1.2); the page [Galois invariants of the p-adic complex numbers](../../../galois-invariants-of-the-p-adic-complex-numbers/README.md) states it for finite extensions of $\mathbb{Q}_p$

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: §14.1, pp. 234–236 (Input 1: a character $\psi$ whose image $\psi(G_0)$ contains $\mathbb{Z}_p$ as an open subgroup; the bracketed description of Sen's situation), p. 237 (review of Sen's situation, axiom (TS1), Lemma 14.1.3 "Axiom (TS1) is satisfied in Sen's situation with any $c_1 > 0$" with its proof, which notes "We will not need normality"); Lemma 14.1.4, p. 238; axiom (TS3) and Proposition 14.1.7, p. 240; Lemma 14.1.9 with its proof, pp. 242–243 (its statement names the generator $\gamma_0$ but writes the operator as $\gamma - \lambda$); Proposition 2.1.2, p. 12; Theorem 13.1.2, p. 199; Definition 1.3.1 (p-adic field).
- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  Corollary 1.96, p. 38, and Proposition 1.104 (3), p. 39 ("If $\lambda$ is a principal unit which is not a root of unity"), the corresponding statements for a totally ramified $\mathbb{Z}_p$-extension.
