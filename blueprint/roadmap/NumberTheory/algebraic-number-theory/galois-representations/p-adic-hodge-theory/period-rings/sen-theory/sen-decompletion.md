# Sen's almost étale descent and decompletion for C-representations

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $C$ the completion of an algebraic closure $\bar K$, $G = G_K$, and $v$ the valuation of $C$, with $v(M) = \min_{i,j} v(m_{ij})$ for a matrix $M = (m_{ij})$ over $C$. Fix a totally ramified $\mathbb{Z}_p$-extension $K_\infty \subset \bar K$ of $K$ with $\Gamma = \operatorname{Gal}(K_\infty/K)$, $\Gamma_m$, $K_m$, $\gamma$, $\gamma_m$, the normalized traces $R_r$ and the spaces $X_r$ as on [Tate's normalized traces](tate-normalized-traces.md). Let $H = G_{K_\infty}$, so that $C^H = \hat K_\infty$, and let $c_1, c_2 > 0$ be constants, independent of $r$, with $v(R_r(x)) \ge v(x) - c_1$ for $x \in \hat K_\infty$ and $v((\gamma_r - 1)^{-1}x) \ge v(x) - c_2$ for $x \in X_r$. All $H^1$ are pointed sets of continuous $1$-cocycles modulo equivalence; $K_\infty$ and $\hat K_\infty$ carry their valuation topologies. For every $d \ge 1$:

1. $H^1_{\mathrm{cont}}(H, \mathrm{GL}_d(C)) = 1$ (almost étale descent);
2. inflation is a bijection $H^1_{\mathrm{cont}}(\Gamma, \mathrm{GL}_d(\hat K_\infty)) \to H^1_{\mathrm{cont}}(G, \mathrm{GL}_d(C))$;
3. the inclusion $\mathrm{GL}_d(K_\infty) \subset \mathrm{GL}_d(\hat K_\infty)$ induces a bijection $H^1_{\mathrm{cont}}(\Gamma, \mathrm{GL}_d(K_\infty)) \to H^1_{\mathrm{cont}}(\Gamma, \mathrm{GL}_d(\hat K_\infty))$ (decompletion). More precisely, if $\sigma \mapsto U_\sigma$ is a continuous cocycle of $\Gamma$ in $\mathrm{GL}_d(\hat K_\infty)$ with $v(U_\sigma - 1) > 2c_1 + 2c_2$ for $\sigma \in \Gamma_r$, there is $M \in \mathrm{GL}_d(\hat K_\infty)$ with $v(M - 1) > c_1 + c_2$ such that $U'_\sigma = M^{-1}U_\sigma\sigma(M) \in \mathrm{GL}_d(K_r)$ for every $\sigma \in \Gamma$;
4. hence the map $H^1_{\mathrm{cont}}(\Gamma, \mathrm{GL}_d(K_\infty)) \to H^1_{\mathrm{cont}}(G, \mathrm{GL}_d(C))$ induced by $G \to \Gamma$ and $\mathrm{GL}_d(K_\infty) \subset \mathrm{GL}_d(C)$ is a bijection.

In terms of a $C$-representation $W$ of $G$ of dimension $d$ (a $d$-dimensional $C$-vector space with a continuous semilinear action of $G$), this gives the following.

- The $\hat K_\infty$-vector space $\hat W_\infty = W^H$, with its semilinear action of $\Gamma$, satisfies $C \otimes_{\hat K_\infty} \hat W_\infty \xrightarrow{\sim} W$.
- There are $r \ge 0$ and a $\Gamma$-stable $K_r$-subspace $W_r \subset \hat W_\infty$ with $\hat K_\infty \otimes_{K_r} W_r \xrightarrow{\sim} \hat W_\infty$. It has a $K_r$-basis $e_1, \dots, e_d$ whose cocycle $\sigma \mapsto U_\sigma$ (the matrix of $\sigma$ in this basis) takes values in $\mathrm{GL}_d(K_r)$ and satisfies $v(U_\sigma - 1) > c_1 + c_2$ for $\sigma \in \Gamma_r$.
- The $K_\infty$-space $W_\infty \subset \hat W_\infty$ of $K$-finite vectors (those whose $\Gamma$-translates span a finite-dimensional $K$-space) is $K_\infty \otimes_{K_r} W_r$. It is canonical, although $W_r$ is not, and $e_1, \dots, e_d$ is a basis of $W_r$ over $K_r$, of $W_\infty$ over $K_\infty$ and of $W$ over $C$.

## Depends on

- [Tate's normalized traces](tate-normalized-traces.md), for $K_\infty$, $K_r$, $\gamma_r$, $R_r$, $X_r$ and the constants $c_1$, $c_2$
- [Continuous cohomology](../../../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/continuous-cohomology.md), for continuous cochains, here in the non-abelian form for $H^1$ with coefficients in $\mathrm{GL}_d$

## Proof depends on

- [Almost étale condition for a totally ramified Z_p-extension](ramification-estimates-for-z-p-extensions/almost-etale-condition-for-a-totally-ramified-z-p-extension.md), for the almost étale condition (Corollary 1.96), which provides the elements $\alpha \in C^{H_1}$ with $v(\alpha) \ge -a/2$ and $\sum_{\tau \in H_0/H_1} \tau(\alpha) = 1$ in Lemma 4.16
- [Tate's normalized traces](tate-normalized-traces.md), for (4.10)–(4.11) and for Proposition 1.104 (2), through which $v(\gamma_r(T) - T) > v(T) + c_2$ forces $T = 0$ for $T$ with entries in $X_i$ (Lemma 4.22), and for the splitting $U_2 = R_r(U_2) + (1 - \gamma_r)V$ (Lemma 4.20)
- [Inflation–restriction in degree one for continuous cocycles](inflation-restriction-in-degree-one-for-continuous-cocycles.md), for the exact sequences of pointed sets in the proofs of clauses 1 and 2
- [Galois descent for semilinear actions](galois-descent-for-semilinear-actions.md), for Hilbert's Theorem 90 for $\mathrm{GL}_d$ over the finite Galois extension $C^{H_0}/C^{H}$ with group $H/H_0$ (Fontaine–Ouyang, Theorem 1.114 (3)), in the proof of clause 1
- [Galois invariants of C for a p-adic field](galois-invariants-of-c-for-a-p-adic-field.md), for $C^H = \hat K_\infty$ (Fontaine–Ouyang invoke "Ax-Sen's Lemma"; the statement used is their Proposition 4.9); the page [Galois invariants of the p-adic complex numbers](../../../galois-invariants-of-the-p-adic-complex-numbers/README.md) treats $\mathbb{C}_p$ over finite extensions of $\mathbb{Q}_p$
- the correspondence between isomorphism classes of $d$-dimensional $B$-representations and $H^1_{\mathrm{cont}}(G, \mathrm{GL}_d(B))$ (Fontaine–Ouyang, Proposition 3.7), through which clauses 1–3 are restated for $W$ (Theorems 4.25–4.26); Lemma 4.22 again gives $W_\infty = K_\infty \otimes_{K_r} W_r$ (Proposition 4.28)

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §4.3, p. 96 (setup: $G = G_K$, a fixed totally ramified $\mathbb{Z}_p$-extension $K_\infty$, $H$, $\Gamma_m$, $K_m$, $\gamma_m$, $v(M)$); §4.3.1: Lemma 4.16 (p. 96) and Corollary 4.17 (p. 97), Propositions 4.18 and 4.19, p. 98; §4.3.2: (4.10)–(4.11), Lemma 4.20 (whose conclusion reads $v(M - 1) \ge b - c - d$, while Corollary 4.21 has $b - c_1 - c_2$), Corollary 4.21, Lemma 4.22, Proposition 4.23 with its proof, pp. 98–100, Theorem 4.24, p. 100 (stated without a separate proof; it is the composite of Propositions 4.19 and 4.23); §4.3.3: Theorems 4.25–4.26 with proofs, p. 100 (Theorem 4.26 calls $W_r$ a $K_r$-representation of $\Gamma$, and its proof says $W_r$ is invariant by $\Gamma_r$), Definition 4.27, Proposition 4.28 and Remark 4.29, p. 101; §4.3.4, p. 101 (the basis and the bound $v(U_{\gamma_r} - 1) > c_1 + c_2$). Proposition 3.7, p. 67; Theorem 1.114 (Hilbert's Theorem 90), p. 45; Proposition 4.9, p. 91.
- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: §14.1, pp. 234–235 (Sen's descent from $C_K$ to $\hat K_\infty$ and decompletion to $K_\infty$, with continuity for the valuation topology on $K_\infty$).
