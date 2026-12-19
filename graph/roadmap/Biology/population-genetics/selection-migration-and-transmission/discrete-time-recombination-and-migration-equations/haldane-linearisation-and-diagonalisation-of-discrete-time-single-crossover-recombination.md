# Haldane linearisation and diagonalisation of discrete-time single-crossover recombination

**Model.** Sites $0,1,\dots,n$ carry types from finite sets $X_0,\dots,X_n$; the $n$ links between neighbouring sites are indexed by $k \in \{0, \dots, n-1\}$, link $k$ lying between sites $k$ and $k+1$ (the source's $\alpha = k + \tfrac12$). A population is a probability distribution $p$ on $X=X_0\times\dots\times X_n$. For a set $G$ of links there is the [recombinator](../../linkage-disequilibrium-and-haldane-s-map-functio/recombinator.md) $R_G$. Crossover probabilities satisfy $\rho_k>0$ at every link and $\sum_k\rho_k\le1$, and one generation of [single-crossover recombination](../../linkage-disequilibrium-and-haldane-s-map-functio/recombination-step.md) is

$$\Phi(p)=p+\sum_{k}\rho_k\bigl(R_{\{k\}}(p)-p\bigr).$$

The [linkage-disequilibrium operators](../../linkage-disequilibrium-and-haldane-s-map-functio/ld-operator.md) are $T_G=\sum_{H\supseteq G}(-1)^{|H\setminus G|}R_H$.

**Theorem.** For every population $p$:

1. (recombinators) $R_{\{k\}}(p)$ is the product of the marginals of $p$ on the sites at or before link $k$ and on the sites after it; $R_\varnothing(p)=p$; and $R_{G\cup\{k\}}(p)=R_{\{k\}}(R_G(p))$, so $R_G$ is the composition of the $R_{\{k\}}$, $k\in G$.
2. (Möbius inversion) $R_H(p)=\sum_{G\supseteq H}T_G(p)$.
3. (linearisation) $T_G(\Phi(p))=\sum_{K\supseteq G}z(G,K)\,T_K(p)$, with the [coefficients](../../linkage-disequilibrium-and-haldane-s-map-functio/lin-coeff.md) $z$.
4. (diagonalisation) $U_G(\Phi(p))=\lambda_G\,U_G(p)$ for the [operators](../../linkage-disequilibrium-and-haldane-s-map-functio/eigen-operator.md) $U_G=\sum_{H\supseteq G}c(G,H)\,T_H$, and $T_G(p)=\sum_{H\supseteq G}c^*(G,H)\,U_H(p)$.
5. (solution) $\Phi^t(p)=\sum_G a_G(t)\,R_G(p)$ for every $t$, with the [coefficients](../../linkage-disequilibrium-and-haldane-s-map-functio/solution-coeff.md)

    $$a_G(t)=\sum_{M\subseteq G}(-1)^{|G\setminus M|}\sum_{H\subseteq M}\sum_{K\subseteq H}c(H,M)\,\lambda_H^t\,c^*(K,H).$$

6. If every block of $G$ has at most two inner links (every segment into which $G$ cuts the links contains at most two links), then $T_G(\Phi(p))=\lambda_G\,T_G(p)$.
7. (limit) $R_{L}(p)$ is the product of the one-site marginals of $p$, and there are $C$ and $0\le r<1$ with $\sum_x\bigl|\Phi^t(p)(x)-R_{L}(p)(x)\bigr|\le C\,r^t$ for every $t$: convergence to linkage equilibrium, exponentially fast.

Moreover $z(\varnothing,\varnothing)=1-\sum_k\rho_k$; for $G\subseteq K$, $z(G,K)$ is the product over the [blocks](../../../../Combinatorics/integer-compositions/compositions-of-integers/blocks.md) $B$ of $G$ of the [coefficients](../../linkage-disequilibrium-and-haldane-s-map-functio/lin-coeff-in.md) $z^{(B)}(\varnothing,K\cap I_B)$ of the subsystems $B$, where $I_B$ is the set of links inside $B$; and $z(G,G)=\lambda_G$, where the [eigenvalue](../../linkage-disequilibrium-and-haldane-s-map-functio/eigenvalue.md)

$$\lambda_G=\prod_{B\in\mathrm{blocks}(G)}\Bigl(1-\sum_{k\in I_B}\rho_k\Bigr)$$

is the probability that independent single-crossover events, one in each block of $G$ with the [crossover law](../../linkage-disequilibrium-and-haldane-s-map-functio/crossover-law.md), all [avoid](../../linkage-disequilibrium-and-haldane-s-map-functio/avoids.md) the links inside their blocks (no further crossover inside any segment of $G$). Also $\lambda_G<\lambda_H$ for $G\subsetneq H$; the [coefficients](../../linkage-disequilibrium-and-haldane-s-map-functio/eigen-coeff.md) $c$ satisfy $c(G,G)=1$ and

$$c(G,H)=\frac{\sum_{H\supsetneq K\supseteq G}c(G,K)\,z(K,H)}{\lambda_G-\lambda_H}\qquad(H\supsetneq G);$$

and the [coefficients](../../linkage-disequilibrium-and-haldane-s-map-functio/inv-coeff.md) $c^*$ of the inverse transformation satisfy $c^*(G,G)=1$ and $c^*(G,K)=-\sum_{K\supsetneq H\supseteq G}c^*(G,H)\,c(H,K)$ for $K\supsetneq G$.

## Sources

- Ute von Wangenheim, Ellen Baake and Michael Baake, "Single–crossover recombination in discrete time", arXiv:0906.1678 (2009), Sections 3–7 (closed solution in continuous time; linearisation via the commutator; diagonalisation, eigenvalues $\lambda_G$, recursion for $c(G,H)$ and Proposition 7), <https://doi.org/10.48550/arXiv.0906.1678>; published in *Journal of Mathematical Biology* 60 (2010) 727–760, <https://doi.org/10.1007/s00285-009-0277-4>. The positivity assumption on every $\rho_\alpha$ is that of Section 2 of the source, used in Lemma 5.
