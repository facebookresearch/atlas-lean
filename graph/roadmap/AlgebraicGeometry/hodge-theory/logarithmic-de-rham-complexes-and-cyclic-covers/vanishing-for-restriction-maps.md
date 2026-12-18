# Vanishing for restriction maps

Let $X$ be a projective nonsingular variety of dimension $n$ over an algebraically closed field $k$,
$D = \sum_{j=1}^r D_j$ a reduced normal crossing divisor, and $(\mathcal{E}, \nabla)$ an
[integrable logarithmic connection](integrable-logarithmic-connections.md) along $D$ on a locally free
sheaf $\mathcal{E}$ of finite rank. Say that $\nabla$ **satisfies $E_1$-degeneration** when its Hodge
to de Rham spectral sequence

$$E_1^{ab} = H^b(X, \Omega^a_X(\log D) \otimes \mathcal{E}) \Longrightarrow \mathbb{H}^{a+b}(X,
\Omega^\bullet_X(\log D) \otimes \mathcal{E})$$

degenerates at $E_1$, and suppose that it does.

1. **Lemma 4.2.** Suppose that $\operatorname{Res}_{D_j}(\nabla) + \mu \cdot \mathrm{id}$ is an
   automorphism of $\mathcal{E}|_{D_j}$ for every $j$ and every integer $\mu \ge 0$ (condition $(!)$).
   Then for each effective divisor $D' = \sum_j \mu_j D_j$ and each $b$, the map $H^b(X,
   \mathcal{O}_X(-D') \otimes \mathcal{E}) \to H^b(X, \mathcal{E})$ induced by $\mathcal{O}_X(-D')
   \subseteq \mathcal{O}_X$ is onto.
2. **Variant 4.3.** For $D' = \sum_{j=1}^s \mu_j D_j \ge 0$ with $s \le r$, the same surjectivity
   holds as soon as $\operatorname{Res}_{D_j}(\nabla) + \mu \cdot \mathrm{id}$ is an automorphism for
   $j = 1, \dots, s$ and $0 \le \mu \le \mu_j - 1$.
3. **Lemma 4.4.** Suppose that $\operatorname{Res}_{D_j}(\nabla) - \mu \cdot \mathrm{id}$ is an
   automorphism for $j = 1, \dots, s$ and $1 \le \mu \le \mu_j$, as happens for instance under
   condition $(*)$. Then, with $D' = \sum_{j=1}^s \mu_j D_j$ and $\omega_X = \Omega^n_X$, each map
   $H^b(X, \omega_X(D) \otimes \mathcal{E}) \to H^b(X, \omega_X(D + D') \otimes \mathcal{E})$ is
   one-to-one.

## Depends on

- [Integrable logarithmic connections and their residues](integrable-logarithmic-connections.md),
  for $(\mathcal{E}, \nabla)$, its residues and its logarithmic de Rham complex
- [Residue conditions and quasi-isomorphisms of logarithmic de Rham complexes](residue-conditions-and-quasi-isomorphisms.md),
  for the conditions $(*)$ and $(!)$

## Proof depends on

- [Residue conditions and quasi-isomorphisms of logarithmic de Rham complexes](residue-conditions-and-quasi-isomorphisms.md),
  for the quasi-isomorphisms between the logarithmic de Rham complexes of $\mathcal{E}$ and of its
  twists by $-D'$ and $D'$

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): Assumptions 4.1, Lemma 4.2, Variant 4.3 and Lemma 4.4
  with their proofs, pp. 35–37.
